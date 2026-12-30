#!/usr/bin/env python3
"""Adversarial checks for release artifact identity and safe extraction.

These tests create local throwaway Git repositories; they do not run Cargo.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import io
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tarfile
import tempfile
import tomllib
import unittest
from unittest.mock import patch

import check_distribution

from check_distribution import (
    DistributionError, File, check_package, clean_candidate, compare_files, compare_package_metadata,
    digest, extract_checked, license_inventory, read_archive, tracked_files, validate,
    SOURCE_ROOTS, check_source_roots,
)
from check_installation import (
    check_documentation, check_registry_links, native_decision_counts, check_native_decision_summary,
)

ROOT = Path(__file__).resolve().parents[1]
# Shell, YAML and Python argv spellings of a registry upload, plus the token or
# trusted-publishing action that a publishing workflow would need. Cargo may be
# named directly, by path or through a variable, and global options may take a
# separate value before the subcommand. A false match fails closed.
_SHELL_VALUE = r"""(?:"[^"\n]*"|'[^'\n]*'|[^-+\s\\"']\S*)"""
_ARGV_ITEM = r"""(?:"[^"\n]*"|'[^'\n]*'|[\w.]+)"""
REGISTRY_UPLOAD = (
    re.compile(rf"(?:\bcargo\b|\bCARGO\b)(?:\s*\}}\}})?[^\s\\]*"
               rf"(?:[\s\\]+[-+]\S*(?:[\s\\]+{_SHELL_VALUE})?)*[\s\\]+publish\b"),
    re.compile(rf"""(?:["'][^"'\n]*\bcargo["']|\b[\w.]*(?i:cargo)\w*)\s*,\s*"""
               rf"""(?:{_ARGV_ITEM}\s*,\s*)*["']publish["']"""),
    re.compile(r"CARGO_REGISTRY_TOKEN|crates-io-auth-action"),
)


def release_automation(root):
    """Workflows, composite actions and non-test release scripts, keyed by path."""
    paths = [*root.glob(".github/workflows/*.yml"), *root.glob(".github/workflows/*.yaml"),
             *root.glob(".github/actions/*/action.yml"), *root.glob(".github/actions/*/action.yaml"),
             *root.glob("scripts/*.sh"),
             *(path for path in root.glob("scripts/*.py") if not path.name.startswith("test_"))]
    return {path.relative_to(root).as_posix(): path.read_text(encoding="utf-8") for path in sorted(paths)}


def tracked_cargo_manifests(root):
    listed = subprocess.run(["git", "-C", str(root), "ls-files", "-z", "--", "*Cargo.toml"],
                            check=True, capture_output=True).stdout
    names = [name for name in listed.decode().split("\0") if Path(name).name == "Cargo.toml"]
    return {name: (root / name).read_text(encoding="utf-8") for name in names}


def registry_retirement_problems(manifests, automation):
    """Reasons the retired qleisli CLI package or a sibling could reach a registry."""
    problems = []
    if tomllib.loads(manifests.get("Cargo.toml", "")).get("package", {}).get("name") != "qleisli":
        problems.append("Cargo.toml: the root package must be the retired qleisli CLI")
    for name, text in sorted(manifests.items()):
        package = tomllib.loads(text).get("package")
        if package is not None and package.get("publish") is not False:
            problems.append(f"{name}: the package must declare publish = false")
    problems += [f"{name}: uploads to a Cargo registry" for name, text in sorted(automation.items())
                 if any(pattern.search(text) for pattern in REGISTRY_UPLOAD)]
    return problems


class RegistryRetirementTests(unittest.TestCase):
    """v0.3.1 is the final crates.io release of the qleisli CLI (#858)."""

    def test_historical_review_stays_with_its_indices_in_the_source_archive(self):
        inventory = (ROOT / "release/v0.3.1-cargo-audit/cargo-package-list.txt").read_bytes()
        self.assertEqual(digest(inventory), "b5366431398535d55ee351b201ee3180e64eb07d90fc6077f5fd150ac8423dd1")
        review = "release/stable-acceptance-review.md"
        self.assertIn(review, inventory.decode().splitlines())
        self.assertNotIn("release/stable-baseline-acceptance.json", inventory.decode().splitlines())
        exclusions = tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["exclude"]
        self.assertIn("/" + review, exclusions)
        self.assertIn("/release/stable-*.json", exclusions)

    def test_the_cli_package_and_release_automation_stay_unpublishable(self):
        manifests = tracked_cargo_manifests(ROOT)
        automation = release_automation(ROOT)
        self.assertIn("Cargo.toml", manifests)
        self.assertIn("research/rinf-scalar-gmp/Cargo.toml", manifests)
        self.assertIn("rinf-gmp/backend/Cargo.toml", manifests)
        for required in (".github/workflows/ci.yml", ".github/actions/rust-suite/action.yml",
                         "scripts/validate_local.sh", "scripts/check_distribution.py"):
            self.assertIn(required, automation)
        self.assertEqual(registry_retirement_problems(manifests, automation), [])

    def test_publishable_manifests_and_registry_uploads_reject(self):
        manifest = (ROOT / "Cargo.toml").read_text(encoding="utf-8")
        sibling = '[package]\nname = "research"\nversion = "0.0.0"\npublish = false\n'
        self.assertEqual(registry_retirement_problems({"Cargo.toml": manifest, "r/Cargo.toml": sibling}, {}), [])
        self.assertEqual(manifest.count("\npublish = false\n"), 1)
        for changed, problem in (
            (manifest.replace("\npublish = false\n", "\npublish = true\n"), "Cargo.toml: the package"),
            (manifest.replace("\npublish = false\n", "\n"), "Cargo.toml: the package"),
            (manifest.replace("\npublish = false\n", '\npublish = ["crates-io"]\n'), "Cargo.toml: the package"),
            (manifest.replace('\nname = "qleisli"\n', '\nname = "qleisli-cli"\n', 1), "Cargo.toml: the root"),
        ):
            with self.subTest(manifest=changed[:120]):
                self.assertEqual([item[:len(problem)] for item in registry_retirement_problems(
                    {"Cargo.toml": changed, "r/Cargo.toml": sibling}, {})], [problem])
        for changed in (sibling.replace("publish = false\n", ""), sibling.replace("false", "true")):
            with self.subTest(sibling=changed):
                manifests = {"Cargo.toml": manifest, "r/Cargo.toml": changed}
                self.assertEqual(registry_retirement_problems(manifests, {}),
                                 ["r/Cargo.toml: the package must declare publish = false"])
        self.assertEqual(registry_retirement_problems({}, {}),
                         ["Cargo.toml: the root package must be the retired qleisli CLI"])
        for name, text in (
            ("ci.yml", "      - run: cargo publish --locked\n"),
            ("ci.yml", "      - run: cargo +1.99.1 --locked publish --dry-run\n"),
            ("action.yml", "      run: |\n        cargo \\\n          publish\n"),
            ("release.yml", "        env:\n          CARGO_REGISTRY_TOKEN: ${{ secrets.TOKEN }}\n"),
            ("release.yml", "      - uses: rust-lang/crates-io-auth-action@v1\n"),
            ("ci.yml", "      - run: cargo --config net.retry=2 publish\n"),
            ("ci.yml", "      - run: cargo -Z unstable-options --locked publish\n"),
            ("ci.yml", "      - run: cargo --config 'net.retry = 2' \\\n          publish\n"),
            ("ci.yml", "      - run: ${{ env.CARGO }} publish\n"),
            ("action.yml", '      run: "$CARGO" publish --locked\n'),
            ("action.yml", "      run: ${CARGO} -Z unstable-options publish\n"),
            ("release.sh", "~/.cargo/bin/cargo +1.99.1 publish\n"),
            ("release.sh", '"${CARGO:-cargo}" publish\n'),
            ("release.py", 'run(["cargo", "--locked", "publish"], root)\n'),
            ("release.py", "run(['cargo', 'publish', '--no-verify'], root)\n"),
            ("release.py", 'run([CARGO, "publish"], root)\n'),
            ("release.py", 'run([self.cargo, "--config", "net.retry=2", "publish"], root)\n'),
            ("release.py", 'run(["/usr/local/bin/cargo", "-Z", "unstable-options", "publish"], root)\n'),
        ):
            with self.subTest(name=name, text=text):
                self.assertEqual(registry_retirement_problems({"Cargo.toml": manifest}, {name: text}),
                                 [f"{name}: uploads to a Cargo registry"])
        for text in ('run(["cargo", "package", "--offline", "--list"], root)\n',
                     "      - run: cargo package --locked --list\n",
                     "      - run: cargo --config net.retry=2 package --list\n",
                     '      run: "$CARGO" package --locked --list\n',
                     'run([CARGO, "package", "--list"], root)\n',
                     'require(cargo["package"]["publish"] is False, "publish")\n',
                     "# qlirgo keeps its own cargo publishing approvals.\n"):
            with self.subTest(text=text):
                self.assertEqual(registry_retirement_problems({"Cargo.toml": manifest}, {"ok.yml": text}), [])

    def test_the_support_crate_is_the_only_intended_registry_package(self):
        from stage_qlirgo_support import NAME, support_manifest

        source = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))
        version = source["package"]["version"]
        manifest = tomllib.loads(support_manifest(source, version).decode())
        package = manifest["package"]
        self.assertEqual((package["name"], package["version"], package["license"]),
                         (NAME, version, "Apache-2.0"))
        self.assertNotIn("publish", package)
        self.assertIs(package["autobins"], False)
        self.assertNotIn("bin", manifest)
        self.assertEqual(manifest["lib"], dict(name="qleisli_tooling", path="src/lib.rs",
                                               test=False, doctest=False))


class SupportCrateTests(unittest.TestCase):
    def test_local_candidate_stages_the_graph_and_refuses_unreviewed_compiler_inputs(self):
        import stage_qlirgo_support as staging

        commit = "c" * 40
        current = tomllib.loads((ROOT / "Cargo.toml").read_text())["package"]["version"]
        # Adapt just the compiler's three local lock entries and its manifests.
        # Shared source selection, archive inventory and dependency checks are real.
        def capture(version, *, exclude=None, publish=False):
            def files(root, selected, *, paths):
                self.assertEqual((root, selected), (ROOT, commit))
                result = {}
                for path in paths:
                    source = root / path
                    if path == exclude:
                        continue
                    if source.is_dir():
                        result[path + "/example.rs"] = File(b"// directory input\n")
                    else:
                        raw = source.read_bytes()
                        if path in {"Cargo.toml", "Cargo.lock", "stdlib/Qlirgo.toml"}:
                            raw = raw.replace(f'version = "{current}"'.encode(), f'version = "{version}"'.encode())
                        if publish and path == "Cargo.toml":
                            raw = raw.replace(b"publish = false", b"publish = true")
                        result[path] = File(raw)
                return result

            with patch.object(staging, "git", side_effect=[commit.encode(), b"d" * 40]), \
                    patch.object(staging, "tracked_files", side_effect=files):
                return staging.support_files(ROOT, commit)

        for version in ("0.3.5", "0.3.6"):
            files, record = capture(version)
            self.assertEqual(record["product_version"], version)
            self.assertEqual(files["src/qrate_graph.rs"].data, (ROOT / "src/qrate_graph.rs").read_bytes())
            self.assertIn("src/qrate_graph/example.rs", record["inputs"])
            self.assertEqual(tomllib.loads(files["Cargo.toml"].data.decode())["package"]["version"], version)
            for path in ("src/qrate_graph", "src/qrate_graph.rs"):
                with self.subTest(path=path), self.assertRaisesRegex(DistributionError, "missing support crate input"):
                    capture(version, exclude=path)
            with self.assertRaisesRegex(DistributionError, "unpublished"):
                capture(version, publish=True)
        with self.assertRaisesRegex(DistributionError, "unsupported Qleisli"):
            capture("0.3.7")

    def test_the_support_crate_is_staged_as_if_the_compiler_had_no_wide_build(self):
        from stage_qlirgo_support import support_lock, support_manifest

        manifest_text = (ROOT / "Cargo.toml").read_text(encoding="utf-8")
        lock = (ROOT / "Cargo.lock").read_bytes()
        source = tomllib.loads(manifest_text)
        version = source["package"]["version"]
        self.assertIn("qleisli-rinf-gmp", source["dependencies"])
        # Remove GMP by hand, independently of the stager's TOML-based pruning.
        line = 'qleisli-rinf-gmp = { path = "rinf-gmp/arithmetic" }\n'
        self.assertEqual(manifest_text.count(line), 1)
        plain_text = manifest_text.replace(line, "")
        plain_lock = lock.decode()
        for text in (' "qleisli-rinf-gmp",\n', '[[package]]\nname = "qleisli-gmp"\nversion = "VERSION"\n\n',
                     '[[package]]\nname = "qleisli-rinf-gmp"\nversion = "VERSION"\ndependencies = [\n'
                     ' "qleisli-gmp",\n]\n\n'):
            text = text.replace("VERSION", version)
            self.assertEqual(plain_lock.count(text), 1, text)
            plain_lock = plain_lock.replace(text, "")
        plain = tomllib.loads(plain_text)
        legacy = tomllib.loads(manifest_text)
        legacy["features"]["wide-rinf-gmp"] = ["packaged-kernel", "dep:qleisli-rinf-gmp"]
        legacy["dependencies"]["qleisli-rinf-gmp"]["optional"] = True
        for wide_cfg in (False, True):
            self.assertEqual(support_manifest(source, version, declares_wide_cfg=wide_cfg),
                             support_manifest(plain, version, declares_wide_cfg=wide_cfg))
            self.assertEqual(support_manifest(legacy, version, declares_wide_cfg=wide_cfg),
                             support_manifest(plain, version, declares_wide_cfg=wide_cfg))
        self.assertEqual(support_lock(lock, version), support_lock(plain_lock.encode(), version))
        for generated in (support_manifest(source, version), support_lock(lock, version)):
            for marker in ("qleisli-gmp", "qleisli-rinf-gmp", 'links = "gmp"', "rinf-gmp/"):
                self.assertNotIn(marker.encode(), generated)

    def test_the_root_package_route_is_retired_from_0_3_2(self):
        from contextlib import redirect_stderr

        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            for version, validated in (("0.3.2", False), ("0.4.0", False), ("0.3.1", True)):
                (root / "Cargo.toml").write_text(f'[package]\nname = "qleisli"\nversion = "{version}"\n')
                argv = ["check_distribution.py", "--root", str(root), "--report", str(root / "report.json")]
                with self.subTest(version=version), patch.object(sys, "argv", argv), \
                        patch("check_distribution.validate", side_effect=DistributionError("ran")) as run, \
                        redirect_stderr(io.StringIO()) as stderr:
                    self.assertEqual(check_distribution.main(), 1 if validated else 2)
                    self.assertIs(run.called, validated)
                    if not validated:
                        self.assertIn("check_maintained_support.py", stderr.getvalue())

    def test_the_support_crate_refuses_an_unreviewed_wide_build(self):
        from stage_qlirgo_support import support_lock, support_manifest

        source = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))
        version = source["package"]["version"]
        lock = (ROOT / "Cargo.lock").read_text(encoding="utf-8")
        manifests = []
        for edit in (lambda m: m["dependencies"]["qleisli-rinf-gmp"].update(path="research/rinf-scalar-gmp"),
                     lambda m: m["dependencies"]["qleisli-rinf-gmp"].update(optional=True),
                     lambda m: m["features"]["packaged-kernel"].append("dep:qleisli-rinf-gmp"),
                     lambda m: m["features"].update(default=["packaged-kernel"])):
            changed = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))
            edit(changed)
            manifests.append(changed)
        for changed in manifests:
            with self.subTest(manifest=changed.get("features")), \
                    self.assertRaisesRegex(DistributionError, "wide dependency"):
                support_manifest(changed, version)
        dependency = '[[package]]\nname = "qleisli-gmp"\nversion = "VERSION"\n'.replace("VERSION", version)
        self.assertEqual(lock.count(dependency), 1)
        for changed in (lock.replace(dependency, dependency + 'dependencies = [\n "toml",\n]\n'),
                        lock.replace(' "qleisli-rinf-gmp",\n', ' "qleisli-gmp",\n "qleisli-rinf-gmp",\n', 1)):
            with self.subTest(lock=changed[:0]), self.assertRaisesRegex(DistributionError, "local lock graph"):
                support_lock(changed.encode(), version)

    def test_ordinary_support_audit_binds_the_audited_native_build(self):
        from check_maintained_support import verify_native_runtime
        from ci_source_checks import describe

        root = Path(__file__).resolve().parents[1]
        manifest = root / ".github/ci/source-checks.json"
        binding = dict(head="a" * 40, working_inputs_sha256="b" * 64)
        commands = [dict(argv=command, status="passed")
                    for command in describe("native-runtime", root=root)["commands"]]
        with tempfile.TemporaryDirectory() as directory:
            kernel = Path(directory).resolve() / "checker"
            kernel.write_bytes(b"audited checker")
            sha = digest(kernel.read_bytes())
            path = kernel.with_name("results.json")
            record = dict(format=1, group="native-runtime", status="passed", binding=binding,
                          manifest_sha256=digest(manifest.read_bytes()), commands=commands,
                          kernel=dict(path=str(kernel), sha256=sha))
            with patch("check_maintained_support.snapshot", return_value=binding):
                raw = json.dumps(record).encode()
                path.write_bytes(raw)
                self.assertEqual(verify_native_runtime(root, kernel, sha, path), digest(raw))
                for changed, message in (
                    (dict(binding=binding | {"head": "c" * 40}), "candidate inputs"),
                    (dict(commands=commands[:-1]), "reviewed command set"),
                    (dict(kernel=record["kernel"] | {"sha256": "0" * 64}), "audited native build"),
                ):
                    with self.subTest(changed=changed), self.assertRaisesRegex(DistributionError, message):
                        path.write_text(json.dumps(record | changed))
                        verify_native_runtime(root, kernel, sha, path)

    def test_ordinary_support_audit_requires_each_original_workspace_lock(self):
        from check_maintained_support import selected_pin, verify_locks
        from check_qlirgo_support import WORKSPACES

        root = Path(__file__).resolve().parents[1]
        for version in ("0.3.1", "0.3.2", "0.3.3", "0.3.4"):
            pinned = selected_pin(root, version)
            self.assertEqual(pinned["version"], version)
            self.assertEqual(set(pinned["locks"]), set(WORKSPACES))
            original = {name: dict(original_lock_sha256=sha) for name, sha in pinned["locks"].items()}
            verify_locks(original, pinned["locks"])
            for workspace in WORKSPACES:
                changed = original | {workspace: dict(original_lock_sha256="0" * 64)}
                with (self.subTest(version=version, workspace=workspace),
                      self.assertRaisesRegex(DistributionError, "locks differ")):
                    verify_locks(changed, pinned["locks"])
            with self.subTest(version=version), self.assertRaisesRegex(DistributionError, "pairing pin"):
                verify_locks({".": original["."]}, pinned["locks"])

    def test_unpublished_support_links_all_four_original_locks(self):
        for version in ("0.3.3", "0.3.4", "0.3.5", "0.3.6"):
            with self.subTest(version=version):
                self.check_unpublished_support(version)

    def check_unpublished_support(self, version):
        from check_maintained_support import verify_locks
        from check_qlirgo_support import NAME, REGISTRY, WORKSPACES, capture_companion, verify_resolution
        from stage_qlirgo_support import verify_v033_unix_pins

        package = Path("/captured/qleisli-tooling")
        support = (f'version = 4\n\n[[package]]\nname = "qleisli-tooling"\nversion = "{version}"\n'
                   'dependencies = [\n "rustix",\n]\n\n')
        libc = "0.2.191" if version in ("0.3.5", "0.3.6") else "0.2.182"
        for dependency, pin in (("libc", libc), ("rustix", "1.1.6")):
            support += (f'[[package]]\nname = "{dependency}"\nversion = "{pin}"\n'
                        f'source = "{REGISTRY}"\nchecksum = "{"f" * 64}"\n\n')
        unix = '[target.\'cfg(unix)\'.dependencies]\nrustix = { version = "=1.1.6", features = ["fs"] }\n'
        verify_v033_unix_pins(tomllib.loads(unix), support.encode())
        files, locks = {}, {}
        for workspace in WORKSPACES:
            name = "qlirgo" if workspace == "." else Path(workspace).name + "-engine"
            manifest = f'[package]\nname = "{name}"\nversion = "{version}"\npublish = false\n'
            if workspace == ".":
                manifest += ('[dependencies]\nqleisli = { workspace = true }\n'
                             f'[workspace.dependencies]\nlibc = "={libc}"\n')
            else:
                manifest += '[dependencies]\n'
            manifest += f'qleisli = {{ package = "qleisli-tooling", version = "={version}" }}\n' + unix
            manifest += 'libc = { workspace = true }\n' if workspace == "." else f'libc = "={libc}"\n'
            lock = support + (f'[[package]]\nname = "{name}"\nversion = "{version}"\n'
                              'dependencies = [\n "qleisli-tooling",\n "libc",\n "rustix",\n]\n')
            files[str(Path(workspace) / "Cargo.toml")] = File(manifest.encode())
            files[str(Path(workspace) / "Cargo.lock")] = File(lock.encode())
            locks[workspace] = digest(lock.encode())

        def capture(original):
            with patch("check_qlirgo_support.git", return_value=b"a" * 40), \
                    patch("check_qlirgo_support.tracked_files", return_value=original.copy()):
                return capture_companion(ROOT, "a" * 40, package, version, support.encode())

        linked, receipts = capture(files)
        verify_locks(receipts, locks)
        for workspace in WORKSPACES:
            manifest = str(Path(workspace) / "Cargo.toml")
            lock = str(Path(workspace) / "Cargo.lock")
            self.assertEqual(files[lock], linked[lock])
            self.assertIn(f'path = "{package}"'.encode(), linked[manifest].data)
            for path, before, after in (
                (manifest, b"=1.1.6", b"=1.1.3"), (manifest, f"={libc}".encode(), libc.encode()),
                (manifest, f"={version}".encode(), b"=0.3.2"), (lock, b"1.1.6", b"1.1.3"),
                (lock, libc.encode(), b"0.2.177"), (lock, f'"{version}"'.encode(),
                                                  f'"{version}"\nchecksum = "fake"'.encode()),
            ):
                changed = File(files[path].data.replace(before, after, 1))
                with self.subTest(path=path, after=after), self.assertRaises(DistributionError):
                    capture(files | {path: changed})
            if version in ("0.3.5", "0.3.6"):
                for path, before, after in (
                    (manifest, b"publish = false", b"publish = true"),
                    (manifest, b"publish = false", b""),
                    (manifest, b"name = ", b'name = "other"\n# '),
                    (lock, b'"rustix",', b'"unreviewed",'),
                    (lock, f'version = "{version}"'.encode(), f'version = "{version}"\nsource = "'.encode() +
                     REGISTRY.encode() + b'"\nchecksum = "' + b"f" * 64 + b'"'),
                ):
                    changed = File(files[path].data.replace(before, after, 1))
                    self.assertNotEqual(files[path].data, changed.data)
                    with self.subTest(path=path, after=after), self.assertRaises(DistributionError):
                        capture(files | {path: changed})
                old_libc = {path: File(files[path].data.replace(b"0.2.191", b"0.2.190"))
                            for path in (manifest, lock)}
                with self.subTest(workspace=workspace), self.assertRaisesRegex(DistributionError, "0.2.191"):
                    capture(files | old_libc)

        selected = dict(name=NAME, id="local", version=version, source=None,
                        manifest_path=str(package / "Cargo.toml"), targets=[dict(kind=["lib"])])
        metadata = dict(packages=[selected], workspace_members=["tool"],
                        resolve=dict(nodes=[dict(id="tool", deps=[dict(name="qleisli", pkg="local")])]))
        verify_resolution(metadata, package, version)
        for change in (dict(source=REGISTRY), dict(manifest_path="/other/Cargo.toml"), dict(version="0.3.2")):
            with self.subTest(change=change), self.assertRaises(DistributionError):
                verify_resolution(metadata | dict(packages=[selected | change]), package, version)

    def test_support_pin_selection_refuses_mutable_or_incomplete_selectors(self):
        from check_maintained_support import selected_pin
        from check_qleisli_sources import PIN

        pinned = selected_pin(ROOT, "0.3.2")

        def selected(pin, *, version="0.3.2", table="support-pair", schema=1, requested="0.3.2"):
            table = f"{table}.{json.dumps(version)}"
            lines = [f"format = {json.dumps(schema)}", "", f"[{table}]"]
            lines += [f"{key} = {json.dumps(value)}" for key, value in pin.items() if key != "locks"]
            if "locks" in pin:
                lines += ["", f"[{table}.locks]"]
                lines += [f"{json.dumps(name)} = {json.dumps(sha)}" for name, sha in pin["locks"].items()]
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / PIN
                path.parent.mkdir(parents=True)
                path.write_text("\n".join(lines) + "\n", encoding="utf-8")
                return selected_pin(Path(directory), requested)

        self.assertEqual(selected(pinned), pinned)
        for version in ("0.3.5-rc", "0.3.6"):
            with self.subTest(version=version), self.assertRaisesRegex(DistributionError, "no exact"):
                selected(dict(pinned, version=version), requested=version, version=version)
        commit, locks = pinned["commit"], pinned["locks"]
        exact = "no exact support-linked companion pin"
        all_locks = "must pin all four original companion locks"
        for label, changes, message in (
            ("branch", dict(commit="ci/v032-source-linked-qlidoc"), exact),
            ("default branch", dict(commit="main"), exact),
            ("tag", dict(commit="v0.3.2"), exact),
            ("short SHA", dict(commit=commit[:7]), exact),
            ("uppercase SHA", dict(commit=commit.upper()), exact),
            ("SHA with newline", dict(commit=commit + "\n"), exact),
            ("SHA-256 object name", dict(commit=commit + "0" * 24), exact),
            ("integer commit", dict(commit=int(commit[:12], 16)), exact),
            ("previous linter", dict(linter="qlinties"), exact),
            ("version mismatch", dict(version="0.3.1"), exact),
            ("extra selector", dict(branch="main"), exact),
            ("missing lock table", dict(locks=None), exact),
            ("missing workspace lock", dict(locks={k: v for k, v in locks.items() if k != "rust/qlidoc"}),
             all_locks),
            ("extra workspace lock", dict(locks=locks | {"rust/qliprf": "a" * 64}), all_locks),
            ("non-hex lock", dict(locks=locks | {".": "g" * 64}), all_locks),
            ("short lock", dict(locks=locks | {"rust/qlilint": locks["rust/qlilint"][:63]}), all_locks),
            ("uppercase lock", dict(locks=locks | {"rust/qlifmt": locks["rust/qlifmt"].upper()}), all_locks),
        ):
            changed = {key: value for key, value in (pinned | changes).items() if value is not None}
            with self.subTest(label), self.assertRaisesRegex(DistributionError, message):
                selected(changed)
        for label, options in (
            ("unpinned version", dict(requested="0.3.3")),
            ("release pin table", dict(table="pair")),
            ("unknown format", dict(schema=2)),
            ("string format", dict(schema="1")),
        ):
            with self.subTest(label), self.assertRaisesRegex(DistributionError, exact):
                selected(pinned, **options)

    def test_local_check_requires_the_selected_companion_and_all_its_locks_before_cargo(self):
        for version in ("0.3.5", "0.3.6"):
            with self.subTest(version=version):
                self.check_companion_pin(version)

    def check_companion_pin(self, version):
        import check_qlirgo_support as support

        commit = "b" * 40
        locks = {name: digest(name.encode()) for name in support.WORKSPACES}
        raw = ('format = 1\n[support-pair."0.3.5"]\nversion = "0.3.5"\nlinter = "qlilint"\n'
               f'commit = "{commit}"\n[support-pair."0.3.5".locks]\n' +
               "".join(f'"{name}" = "{sha}"\n' for name, sha in locks.items())).encode()
        raw = raw.replace(b"0.3.5", version.encode())
        if version == "0.3.6":
            with self.assertRaisesRegex(DistributionError, "no exact support-linked companion"):
                support.support_pin(raw, version)
            self.assertEqual(support.support_pin(raw, version, local=True)["locks"], locks)
        workspace = {name: dict(original_lock_sha256=value) for name, value in locks.items()}
        with (tempfile.TemporaryDirectory() as directory,
              patch.object(support, "support_files", return_value=({}, dict(product_version=version))),
              patch.object(support, "git", return_value=raw),
              patch.object(support, "verify_package", return_value={"Cargo.lock": File(b"linked")}),
              patch.object(support, "capture_companion") as capture):
            root = Path(directory)
            archive = root / "package"
            archive.write_bytes(b"test archive")

            def check(selected):
                support.check(root, "a" * 40, root, selected, archive, root / "missing-checker", root / "work")

            with self.assertRaisesRegex(DistributionError, "commit differs"):
                check("c" * 40)
            capture.assert_not_called()
            for name in locks:
                capture.return_value = {}, workspace | {name: dict(original_lock_sha256="0" * 64)}
                with self.subTest(name=name), self.assertRaisesRegex(DistributionError, "locks differ"):
                    check(commit)
            capture.return_value = {}, workspace
            with self.assertRaisesRegex(DistributionError, "native Lean checker"):
                check(commit)

    def test_archive_retains_the_exact_library_and_has_no_binary(self):
        from stage_qlirgo_support import NAME, verify_package

        manifest = b'[package]\nname = "qleisli-tooling"\nversion = "0.3.2"\nautobins = false\n'
        files = {"Cargo.toml": File(manifest), "Cargo.lock": File(b"version = 4\n"),
                 "src/lib.rs": File(b"pub fn bundled() {}\n")}

        def archive(**overrides):
            output = io.BytesIO()
            entries = {name: item.data for name, item in files.items()}
            entries["Cargo.toml.orig"] = manifest
            entries.update(overrides)
            with tarfile.open(fileobj=output, mode="w:gz") as stream:
                for name, data in entries.items():
                    member = tarfile.TarInfo(f"{NAME}-0.3.2/{name}")
                    member.size = len(data)
                    stream.addfile(member, io.BytesIO(data))
            return output.getvalue()

        verify_package(archive(), files, "0.3.2")
        for changes, message in (
            ({"src/lib.rs": b"pub fn other() {}\n"}, "tracked bytes changed"),
            ({"src/bin/cli.rs": b"fn main() {}\n"}, "archive inventory mismatch"),
            ({"Cargo.toml": manifest.replace(b"false", b"true")}, "changed the support package interface"),
        ):
            with self.subTest(changes=changes), self.assertRaisesRegex(DistributionError, message):
                verify_package(archive(**changes), files, "0.3.2")

    def test_companion_link_uses_the_new_dependency_edge_and_preserves_other_pins(self):
        from check_qlirgo_support import NAME, REGISTRY, linked_lock, linked_manifest

        manifest = '[package]\nversion = "0.3.1"\n[dependencies]\nqleisli = "=0.3.1"\ntoml_edit = "=0.22.27"\n'
        edited, old_package = linked_manifest(manifest, "rust/qlilint", "0.3.1", Path("/tmp/captured-support"))
        self.assertEqual(tomllib.loads(edited.decode())["dependencies"]["qleisli"],
                         dict(package=NAME, version="=0.3.1", path="/tmp/captured-support"))
        with self.assertRaisesRegex(DistributionError, "exact reviewed package pin"):
            linked_manifest(manifest.replace("=0.3.1", "^0.3.1"), "rust/qlilint", "0.3.1", Path("/tmp/unused"))
        candidate = manifest.replace("0.3.1", "0.3.2").replace('[dependencies]', '[workspace.dependencies]')
        candidate = candidate.replace('qleisli = "=0.3.2"',
                                      'qleisli = { package = "qleisli-tooling", version = "=0.3.2" }')
        captured, candidate_package = linked_manifest(candidate, ".", "0.3.2", Path("/tmp/captured-support"))
        self.assertEqual(candidate_package, NAME)
        self.assertEqual(tomllib.loads(captured.decode())["workspace"]["dependencies"]["qleisli"],
                         dict(package=NAME, version="=0.3.2", path="/tmp/captured-support"))
        support = b'version = 4\n\n[[package]]\nname = "qleisli-tooling"\nversion = "0.3.1"\ndependencies = [\n "toml_edit",\n]\n'
        locked = (f'version = 4\n\n[[package]]\nname = "qleisli"\nversion = "0.3.1"\n'
                  f'source = "{REGISTRY}"\nchecksum = "{"a" * 64}"\n\n'
                  f'[[package]]\nname = "qlirgo"\nversion = "0.3.1"\ndependencies = [\n "qleisli",\n "toml_edit",\n]\n\n'
                  f'[[package]]\nname = "toml_edit"\nversion = "0.22.27"\nsource = "{REGISTRY}"\n'
                  f'checksum = "{"c" * 64}"\n').encode()
        actual = tomllib.loads(linked_lock(locked, old_package, "0.3.1", support).decode())["package"]
        self.assertEqual(actual[0], tomllib.loads(support.decode())["package"][0])
        self.assertEqual(actual[1]["dependencies"], [NAME, "toml_edit"])
        self.assertEqual(actual[2], tomllib.loads(locked.decode())["package"][2])


class QuickstartDocumentationTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.package = dict(name="qleisli", version="0.3.0-alpha", readme="README.crates.md")
        self.source = "observe fn main() -> Bit { 0 }\n"
        self.manifest = 'schema-version = 2\n[qrate]\nedition = "2026"\n'
        example = ("<!-- quickstart:bell -->\n```qli\n" + self.source
                   + "```\n<!-- /quickstart:bell -->\n"
                   + "<!-- quickstart:manifest -->\n```toml\n" + self.manifest
                   + "```\n<!-- /quickstart:manifest -->\n")
        self.documents = {
            "README.md": "Development version: 0.3.0-alpha\n" + example,
            "README.crates.md": "Package version: **0.3.0-alpha**\n" + example,
        }
        for name, text in self.documents.items():
            (self.root / name).write_text(text)

    def test_example_validation_does_not_require_installation_instructions(self):
        self.assertEqual(check_documentation(self.root, self.package),
                         (self.source, self.manifest, []))

    def test_missing_stale_duplicate_versions_and_changed_examples_reject(self):
        for name, text in self.documents.items():
            for changed in [
                text.replace("0.3.0-alpha", "0.2.9"),
                text.split("\n", 1)[1],
                text.split("\n", 1)[0] + "\n" + text,
                text.replace("-> Bit { 0 }", "-> Bit { 1 }"),
                text.replace('edition = "2026"', 'edition = "2027"'),
            ]:
                with self.subTest(name=name, changed=changed):
                    path = self.root / name
                    path.write_text(changed)
                    try:
                        with self.assertRaises(ValueError):
                            check_documentation(self.root, self.package)
                    finally:
                        path.write_text(text)


class InstallationNativeSummaryTests(unittest.TestCase):
    def test_positive_contract_counts_are_not_pinned_to_one_std_census(self):
        roots = {"local": 1, "bundled": 24}
        for count, requests in [(78, 2), (100, 4)]:
            text = f"native decisions: {count}; native requests checked: {requests}\n"
            parsed = native_decision_counts(text)
            self.assertEqual(parsed, (count, requests))
            check_native_decision_summary(parsed, roots, {
                "count": count, "requests_checked": requests, "complete": True,
            })

    def test_missing_duplicate_malformed_zero_or_incomplete_text_counts_reject(self):
        good = "native decisions: 78; native requests checked: 2\n"
        for text in [
            "", good + good, "prefix " + good,
            good.replace("78", "not-a-count"), good.replace("2\n", "0\n"),
            good.replace("2\n", "79\n"), good.replace("78", "-78"),
            good + "native decision metadata truncated; counts may be incomplete\n",
        ]:
            with self.subTest(text=text), self.assertRaises(ValueError):
                native_decision_counts(text)

    def test_json_counts_must_match_text_and_cover_all_complete_roots(self):
        roots = {"local": 1, "bundled": 24}
        good = {"count": 78, "requests_checked": 2, "complete": True}
        for field, value in [
            ("count", 77), ("count", "78"), ("count", True),
            ("requests_checked", 0), ("requests_checked", 3),
            ("requests_checked", "2"), ("requests_checked", True),
            ("complete", False),
        ]:
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                check_native_decision_summary((78, 2), roots, {**good, field: value})
        for changed in [{"local": 0, "bundled": 24}, {"local": 1, "bundled": 0},
                        {"local": 1, "bundled": 78}]:
            with self.subTest(roots=changed), self.assertRaises(ValueError):
                check_native_decision_summary((78, 2), changed, good)


class CommandDiagnosticsTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.report = {"commands": []}
        self.commands = check_distribution.Commands(self.root, self.report)

    def invoke(self, stdout, stderr, exit_code=101, **kwargs):
        def child(argv, **options):
            options["stdout"].write(stdout)
            options["stderr"].write(stderr)
            return subprocess.CompletedProcess(argv, exit_code)

        console = io.StringIO()
        with patch.object(check_distribution.subprocess, "run", child), \
                patch.object(sys, "stderr", console):
            if exit_code:
                with self.assertRaises(DistributionError) as raised:
                    self.commands.run(["synthetic", "test"], self.root, **kwargs)
                result = raised.exception
            else:
                result = self.commands.run(["synthetic", "test"], self.root, **kwargs)
        return result, console.getvalue()

    def test_failure_previews_both_streams_and_retains_exact_bytes_and_exit_code(self):
        stdout, stderr = b"test panic details\n\xff", b"Cargo failed\n"
        error, console = self.invoke(stdout, stderr)
        self.assertIn("stdout preview:", console)
        self.assertIn("stderr preview:", console)
        self.assertIn("test panic details\n\ufffd", console)
        self.assertIn("Cargo failed", console)
        record = self.report["commands"][0]
        self.assertEqual(record["exit_code"], 101)
        self.assertEqual(Path(record["stdout"]).read_bytes(), stdout)
        self.assertEqual(Path(record["stderr"]).read_bytes(), stderr)
        self.assertEqual(str(error),
                         f"command failed (101): ['synthetic', 'test']; see {record['stderr']}")

    def test_large_logs_read_bounded_tails_and_disclose_truncation(self):
        stdout = b"omitted stdout prefix" + b"x" * 8192 + b"stdout panic tail"
        stderr = b"omitted stderr prefix" + b"y" * 8192 + b"stderr error tail"
        reads = []
        real_open = Path.open

        class PreviewReader(io.BytesIO):
            def read(self, size=-1):
                reads.append(size)
                return super().read(size)

        def open_path(path, mode="r", *args, **kwargs):
            if mode == "rb":
                return PreviewReader(stdout if path.suffix == ".stdout" else stderr)
            return real_open(path, mode, *args, **kwargs)

        with patch.object(Path, "open", open_path):
            _, console = self.invoke(stdout, stderr)
        self.assertEqual(reads, [8192, 8192])
        self.assertEqual(console.count("truncated to last 8192"), 2)
        self.assertNotIn("omitted stdout prefix", console)
        self.assertNotIn("omitted stderr prefix", console)
        self.assertIn("stdout panic tail", console)
        self.assertIn("stderr error tail", console)
        self.assertEqual((self.root / "logs/00.stdout").read_bytes(), stdout)
        self.assertEqual((self.root / "logs/00.stderr").read_bytes(), stderr)

    def test_success_is_silent_and_returns_exact_stdout_bytes(self):
        stdout = b"success\n\x00\xff"
        returned, console = self.invoke(stdout, b"successful warning\n", exit_code=0)
        self.assertEqual(returned, stdout)
        self.assertEqual(console, "")
        self.assertEqual(self.report["commands"][0]["exit_code"], 0)

    def test_binary_stdout_artifact_is_retained_without_a_console_dump(self):
        archive = self.root / "source.tar"
        payload = b"binary archive payload\x00\xff"
        _, console = self.invoke(payload, b"archive command failed", stdout_path=archive)
        self.assertIn(f"stdout retained as binary artifact: {archive}; preview omitted", console)
        self.assertNotIn("binary archive payload", console)
        self.assertIn("archive command failed", console)
        self.assertEqual(archive.read_bytes(), payload)
        self.assertEqual(self.report["commands"][0]["stdout"], str(archive))

    def test_unreadable_preview_preserves_child_error_and_previews_other_stream(self):
        real_open = Path.open

        def open_path(path, mode="r", *args, **kwargs):
            if mode == "rb" and path.suffix == ".stdout":
                raise OSError("synthetic preview read failure")
            return real_open(path, mode, *args, **kwargs)

        with patch.object(Path, "open", open_path):
            error, console = self.invoke(b"retained stdout", b"remaining stderr")
        self.assertIn("stdout preview unavailable:", console)
        self.assertIn("synthetic preview read failure", console)
        self.assertIn("remaining stderr", console)
        self.assertIn("command failed (101)", str(error))
        self.assertEqual((self.root / "logs/00.stdout").read_bytes(), b"retained stdout")

    def test_console_write_failure_does_not_mask_child_error(self):
        class BrokenConsole(io.StringIO):
            def write(self, text):
                raise BrokenPipeError("synthetic console failure")

        with patch.object(check_distribution, "sys"), \
                patch.object(check_distribution.subprocess, "run") as child:
            check_distribution.sys.stderr = BrokenConsole()
            child.return_value = subprocess.CompletedProcess(["synthetic"], 101)
            with self.assertRaisesRegex(DistributionError, "command failed \\(101\\)"):
                self.commands.run(["synthetic"], self.root)
        self.assertEqual(self.report["commands"][0]["exit_code"], 101)


class ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)

    def test_registry_links_allow_only_current_active_files(self):
        prefix = "https://github.com/MGYamada/Qleisli/blob/"
        historical = prefix + "7844a10d63880a2b6984c093e2dc7a75033d1e1e/docs/language-editions.md"
        (self.root / "README.md").write_text("current")
        self.assertEqual(check_registry_links(self.root,
            f"[current]({prefix}v0.2.8/README.md)", "0.2.8"), [])
        (self.root / "docs/src").mkdir(parents=True)
        (self.root / "docs/src/building.md").write_text("current build guide")
        self.assertEqual(check_registry_links(self.root,
            f"[build]({prefix}v0.3.0-alpha/docs/src/building.md)", "0.3.0-alpha"), [])
        with self.assertRaisesRegex(ValueError, "missing registry link target"):
            check_registry_links(self.root,
                f"[retired]({prefix}v0.3.0-alpha/docs/src/lean-backend-plan-v0.3.md)", "0.3.0-alpha")
        (self.root / "docs/new-guide.md").write_text("derived from current code")
        self.assertEqual(check_registry_links(self.root,
            f"[guide]({prefix}v0.3.0-alpha/docs/new-guide.md)", "0.3.0-alpha"), [])
        (self.root / "docs-old").mkdir()
        (self.root / "docs-old/design.md").write_text("temporary")
        for target in ["README.md", prefix + "main/README.md", prefix + "v0.2.8/missing.md",
                       historical, prefix + "v0.2.8/docs-old/design.md",
                       historical.replace("language-editions", "unreviewed"),
                       historical.replace("7844a10d63880a2b6984c093e2dc7a75033d1e1e", "v0.2.7")]:
            with self.subTest(target=target), self.assertRaises(ValueError):
                check_registry_links(self.root, f"[link]({target})", "0.2.8")

    def test_complete_archive_requires_kernel_source_audit_and_process_client(self):
        files = {name: File(b"source") for name in SOURCE_ROOTS}
        check_source_roots(files)
        for name in ["lean-kernel/Audit.lean", "lean-kernel/Main.lean", "lean-kernel/Tests.lean",
                     "scripts/check_lean_kernel.py", "scripts/SourceAudit.lean", "scripts/lean-syntax.txt",
                     "scripts/test_lean_source_audit.py", "scripts/SourceBuild.lean", "scripts/ci_lean_build.py",
                     "scripts/test_ci_lean_build.py", "scripts/lean_coverage.py", "examples/lean_kernel.rs",
                     "scripts/refresh_current_proof_records.py", "scripts/test_refresh_current_proof_records.py",
                     "scripts/validate_local.sh", "scripts/fetch_mathlib.py"]:
            with self.subTest(name=name), self.assertRaisesRegex(DistributionError, name):
                check_source_roots({key: value for key, value in files.items() if key != name})

    def archive(self, entries):
        path = self.root / "candidate.tar"
        with tarfile.open(path, "w") as archive:
            for name, data, mode, kind in entries:
                member = tarfile.TarInfo(name)
                member.mode, member.type = mode, kind
                member.size = len(data) if kind == tarfile.REGTYPE else 0
                if kind in {tarfile.SYMTYPE, tarfile.LNKTYPE}:
                    member.linkname = "../../outside"
                archive.addfile(member, io.BytesIO(data) if member.isfile() else None)
        return path

    def test_preserves_binary_bytes_executable_mode_and_extracts(self):
        expected = {"NOTICE": File(b"notice\r\n\x00\xff"), "bin/check": File(b"run\n", 0o755)}
        path = self.archive([(name, file.data, file.mode, tarfile.REGTYPE)
                             for name, file in expected.items()])
        actual = read_archive(path, expected=expected)
        destination = self.root / "extracted"
        extract_checked(actual, destination)
        self.assertEqual((destination / "NOTICE").read_bytes(), expected["NOTICE"].data)
        self.assertEqual((destination / "bin/check").stat().st_mode & 0o777, 0o755)

    def test_missing_or_modified_notice_is_rejected(self):
        expected = {"NOTICE": File(b"retain attribution\n"), "src/lib.rs": File(b"code")}
        for changed in [{"src/lib.rs": expected["src/lib.rs"]},
                        dict(expected, NOTICE=File(b"delete attribution\n"))]:
            with self.subTest(changed=changed), self.assertRaises(DistributionError):
                compare_files(changed, expected)

    def test_same_length_byte_corruption_and_mode_change_rejected(self):
        expected = {"source.qli": File(b"original", 0o755)}
        for data, mode in [(b"modified", 0o755), (b"original", 0o644)]:
            path = self.archive([("source.qli", data, mode, tarfile.REGTYPE)])
            with self.subTest(data=data, mode=mode), self.assertRaises(DistributionError):
                read_archive(path, expected=expected)

    def test_traversal_absolute_alias_and_wrong_prefix_rejected(self):
        for name in ["../escape", "/escape", "a/../../escape", "a/./file", "a//file", "a\\file",
                     "C:/escape", "C:escape"]:
            path = self.archive([(name, b"bad", 0o644, tarfile.REGTYPE)])
            with self.subTest(name=name), self.assertRaises(DistributionError):
                read_archive(path)
        path = self.archive([("different/file", b"bad", 0o644, tarfile.REGTYPE)])
        with self.assertRaises(DistributionError):
            read_archive(path, prefix="expected")
        for name in ["expected/C:/escape", "expected/C:escape"]:
            path = self.archive([(name, b"bad", 0o644, tarfile.REGTYPE)])
            with self.subTest(name=name), self.assertRaises(DistributionError):
                read_archive(path, prefix="expected")

    def test_duplicate_regular_or_directory_entries_rejected(self):
        for kind in [tarfile.REGTYPE, tarfile.DIRTYPE]:
            path = self.archive([("same", b"first", 0o644, kind),
                                 ("same", b"second", 0o644, kind)])
            with self.subTest(kind=kind), self.assertRaises(DistributionError):
                read_archive(path)

    def test_links_special_files_and_file_directory_collisions_rejected(self):
        for kind in [tarfile.SYMTYPE, tarfile.LNKTYPE, tarfile.FIFOTYPE, tarfile.CHRTYPE]:
            path = self.archive([("entry", b"", 0o644, kind)])
            with self.subTest(kind=kind), self.assertRaises(DistributionError):
                read_archive(path)
        path = self.archive([("parent", b"file", 0o644, tarfile.REGTYPE),
                             ("parent/child", b"bad", 0o644, tarfile.REGTYPE)])
        with self.assertRaises(DistributionError):
            read_archive(path)

    def test_extra_missing_and_wrong_size_archive_files_rejected(self):
        expected = {"file": File(b"content")}
        for entries in [[], [("extra", b"content", 0o644, tarfile.REGTYPE)],
                        [("file", b"short", 0o644, tarfile.REGTYPE)]]:
            path = self.archive(entries)
            with self.subTest(entries=entries), self.assertRaises(DistributionError):
                read_archive(path, expected=expected)


def fixture_files():
    upstream = b"Upstream permission text\n"
    manifest = {"sources": [{"id": "fixture", "files": [
        {"local": "upstream/fixture/LICENSE", "sha256": digest(upstream)}]}],
        "cases": [{"project": "fixture/case"}]}
    files = {name: File(b"notice\n") for name in
             ["LICENSE", "NOTICE", "CONTRIBUTING.md", "corpus/NOTICE", "corpus/POLICY.md",
              "corpus/fixture/case/main.qli", "corpus/fixture/case/kernel.qli",
              "corpus/fixture/case/README.md"]}
    files["corpus/upstream/fixture/LICENSE"] = File(upstream)
    files["corpus/manifest.json"] = File(json.dumps(manifest).encode())
    files["Cargo.toml"] = File(b"original manifest")
    files["research/semantic-kernel/Cargo.toml"] = File(b"research manifest")
    return files


class MacNativeAuditTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        from audit_macos_native import DYLD, EXECUTABLES, GMP, GMP_INSTALL_NAME, PACKAGE_RUNPATH

        self.entries = (*EXECUTABLES, GMP)
        self.libsystem = "/usr/lib/libSystem.B.dylib"
        for name in self.entries:
            path = self.root / name
            path.parent.mkdir(exist_ok=True)
            path.write_bytes(b"\xcf\xfa\xed\xfe" + name.encode())
            path.chmod(0o755)
        self.policy = dict(format="qleisli.macos-native-baseline", version=1, target="aarch64-apple-darwin",
                           minimum_macos="15.0", os_libraries=[DYLD, self.libsystem],
                           gmp=dict(path=GMP, sha256=digest((self.root / GMP).read_bytes())))
        self.gmp_edge = dict(command="LC_LOAD_DYLIB", install_name=GMP_INSTALL_NAME, compatibility_version="16.0.0")
        self.system_edge = dict(command="LC_LOAD_DYLIB", install_name=self.libsystem)
        self.runpath = PACKAGE_RUNPATH

    def inspect_fixture(self, path, target, kind):
        metadata = dict(deployment=dict(minimum="14.0", sdk="15.0"), rpaths=[], dependencies=[self.system_edge])
        if kind == "EXECUTE":
            metadata["rpaths"] = [self.runpath]
            metadata["dependencies"].append(self.gmp_edge)
        else:
            metadata["dylib"] = dict(current_version="16.0.0")
        return metadata

    def inspect_payload(self, inspector=None):
        from audit_macos_native import audit

        policy = json.dumps(self.policy).encode()
        return audit(self.root, policy, digest(policy), inspect_image=inspector or self.inspect_fixture)

    def test_binds_the_package_and_checks_gmp_dependencies(self):
        report = self.inspect_payload()
        self.assertEqual(set(report["images"]), set(self.entries))
        self.assertEqual(report["linked_bundled_gmp"], {name: True for name in self.entries[:2]})
        self.assertEqual(report["images"][self.entries[-1]]["dependencies"],
                         [dict(self.system_edge, location="os-baseline", resolved=self.libsystem)])

        self.gmp_edge["compatibility_version"] = "17.0.0"
        with self.assertRaisesRegex(DistributionError, "older than the required dylib ABI"):
            self.inspect_payload()
        self.gmp_edge["compatibility_version"] = "16.0.0"

        def extra_dependency(path, target, kind):
            image = self.inspect_fixture(path, target, kind)
            if kind == "DYLIB":
                image["dependencies"].append(dict(command="LC_LOAD_DYLIB", install_name="/usr/lib/extra.dylib"))
            return image

        with self.assertRaisesRegex(DistributionError, "libgmp.*unapproved or unresolved native dependency"):
            self.inspect_payload(extra_dependency)
        (self.root / self.entries[-1]).write_bytes(b"\xcf\xfa\xed\xfe" + b"different library")
        with self.assertRaisesRegex(DistributionError, "GMP digest differs"):
            self.inspect_payload()

    def test_rejects_incompatible_deployment_runpaths_and_inventory(self):
        self.policy["minimum_macos"] = "13.0"
        with self.assertRaisesRegex(DistributionError, "newer than the declared baseline"):
            self.inspect_payload()
        self.policy["minimum_macos"] = "15.0"
        self.runpath = "/opt/homebrew/lib"
        with self.assertRaisesRegex(DistributionError, "run path is outside"):
            self.inspect_payload()
        (self.root / "extra.dylib").write_bytes(b"\xcf\xfa\xed\xfe")
        with self.assertRaisesRegex(DistributionError, "native image inventory differs"):
            self.inspect_payload()

    def test_macos_rehearsal_checks_host_deployment_before_packaging(self):
        from check_ratification_packet import PacketError
        from rehearse_macos_pkg import stage

        files = {name: self.root / name for name in self.entries}
        target = self.policy["target"]

        checker_minimum = "15.0"

        def inspect_fixture(path, target, kind):
            result = self.inspect_fixture(path, target, kind)
            if path.name == "qleisli-kernel":
                result["deployment"]["minimum"] = checker_minimum
            return result

        with patch("rehearse_macos_pkg.inspect_macho", side_effect=inspect_fixture):
            self.assertEqual(
                stage(self.root / "compatible", files, target, "15.0.1"),
                dict(zip(self.entries, ("14.0", "15.0", "14.0"))),
            )
            checker_minimum = "99.0"
            with self.assertRaisesRegex(PacketError, r"qleisli-kernel declares minimum macOS 99\.0"):
                stage(self.root / "incompatible", files, target, "27.2.1")

    def test_macos_rehearsal_requires_both_executables_at_the_reviewed_floor(self):
        from check_ratification_packet import PacketError
        from audit_macos_native import EXECUTABLES
        from rehearse_macos_pkg import stage

        files = {name: self.root / name for name in self.entries}
        target = self.policy["target"]
        minimums = {Path(name).name: "15.0" for name in EXECUTABLES}

        def inspect_fixture(path, target, kind):
            result = self.inspect_fixture(path, target, kind)
            result["deployment"]["minimum"] = minimums.get(path.name, "14.0")
            return result

        with patch("rehearse_macos_pkg.inspect_macho", side_effect=inspect_fixture):
            self.assertEqual(stage(self.root / "reviewed", files, target, "15.7.9", "15.0"),
                             dict(zip(self.entries, ("15.0", "15.0", "14.0"))))
            minimums[Path(EXECUTABLES[0]).name] = "14.0"
            with self.assertRaisesRegex(PacketError, rf"{EXECUTABLES[0]} declares minimum macOS 14\.0, "
                                                     r"not the reviewed floor 15\.0"):
                stage(self.root / "host-floor", files, target, "15.7.9", "15.0")

    def test_refuses_an_os_baseline_gmp_or_a_different_policy_digest(self):
        from audit_macos_native import read_policy

        raw = json.dumps(self.policy).encode()
        with self.assertRaisesRegex(DistributionError, "policy digest differs"):
            read_policy(raw, "0" * 64)
        self.policy["os_libraries"].append("/usr/lib/libgmp.10.dylib")
        raw = json.dumps(self.policy).encode()
        with self.assertRaisesRegex(DistributionError, "exact canonical OS install names"):
            read_policy(raw, digest(raw))

    def test_parses_thin_intel_header_and_refuses_unhandled_loader_commands(self):
        from audit_macos_native import parse_image

        header = ("ql: \nMach header\nmagic cputype cpusubtype caps filetype ncmds sizeofcmds flags\n"
                  "MH_MAGIC_64 X86_64 ALL 0x00 EXECUTE 3 120 NOUNDEFS DYLDLINK\n")
        loads = ("ql:\nLoad command 0\n cmd LC_BUILD_VERSION\n platform 1\n minos 15.0\n sdk 15.2\n"
                 "Load command 1\n cmd LC_LOAD_DYLINKER\n name /usr/lib/dyld (offset 12)\n"
                 "Load command 2\n cmd LC_LOAD_DYLIB\n name /usr/lib/libSystem.B.dylib (offset 24)\n"
                 " current version 1345.0.0\n compatibility version 1.0.0\n")
        result = parse_image(header, loads, "x86_64-apple-darwin", "EXECUTE")
        self.assertEqual(result["deployment"], dict(minimum="15.0", sdk="15.2"))
        with self.assertRaisesRegex(DistributionError, "architecture or image type"):
            parse_image(header, loads, "aarch64-apple-darwin", "EXECUTE")
        with self.assertRaisesRegex(DistributionError, "expected one thin"):
            parse_image(header + header, loads, "x86_64-apple-darwin", "EXECUTE")
        with self.assertRaisesRegex(DistributionError, "unsupported Mach-O load command"):
            parse_image(header, loads.replace("LC_LOAD_DYLIB", "LC_DYLD_ENVIRONMENT"),
                        "x86_64-apple-darwin", "EXECUTE")


class MacLinkInputAuditTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        root = Path(temporary.name).resolve()
        self.image = root / "qleisli-kernel"
        self.link_map = root / "kernel.map"
        self.obj = root / "main.o.export"
        self.archive = root / "libgmp.a"
        self.image.write_bytes(struct.pack("<IIII", 0xFEEDFACF, 0x0100000C, 0, 2) + b"fixture image")
        self.obj.write_bytes(b"direct object")
        self.archive.write_bytes(b"!<arch>\narchive bytes")
        self.map_text = (f"# Path: {self.image}\n# Arch: arm64\n# Object files:\n"
                         f"[  0] linker synthesized\n[  1] {self.obj}\n"
                         f"[  2] {self.archive}(add.o)\n[  3] {self.archive}(unused.o)\n"
                         "# Sections:\n# Address\tSize\tSegment\tSection\n0x1000\t0x30\t__TEXT\t__text\n"
                         "# Symbols:\n# Address\tSize\tFile\tName\n0x1000\t0x10\t[  1] _main\n"
                         "0x1010\t0x20\t[  2] ___gmpz_add\n0x1030\t0x0\t[  3] ltmp1\n"
                         "# Dead Stripped Symbols:\n# \tSize\tFile\tName\n<<dead>>\t0x10\t[  3] _unused\n")
        self.link_map.write_text(self.map_text)
        self.policy = dict(format="qleisli.macos-link-input-policy", version=1, target="aarch64-apple-darwin",
                           build_directory=str(root), link_output=str(self.image),
                           image_sha256=digest(self.image.read_bytes()),
                           map_sha256=digest(self.link_map.read_bytes()),
                           inputs={str(path): digest(path.read_bytes()) for path in (self.obj, self.archive)})

    def inspect(self, pin=None):
        from audit_macos_link_inputs import audit

        raw = json.dumps(self.policy).encode()
        return audit(self.image, self.link_map, raw, pin or digest(raw))

    def change_map(self, text):
        self.link_map.write_text(text)
        self.policy["map_sha256"] = digest(self.link_map.read_bytes())

    def test_identifies_archive_members_with_retained_symbols(self):
        result = self.inspect()
        self.assertEqual(result["image"]["sha256"], self.policy["image_sha256"])
        self.assertEqual(result["inputs"][str(self.archive)],
                         dict(archive_members=["add.o", "unused.o"], members_with_sized_symbols=["add.o"],
                              sized_live_symbols=1, live_symbol_bytes=0x20,
                              sha256=self.policy["inputs"][str(self.archive)], size=self.archive.stat().st_size))
        self.assertEqual(result["inputs"][str(self.obj)]["archive_members"], [])

    def test_accepts_literal_symbol_bytes_and_blank_lines_at_table_boundaries(self):
        raw = self.map_text.replace("# Dead Stripped Symbols:", "\n# Dead Stripped Symbols:").encode()
        raw = raw.replace(b"_main", b"literal string: \x18payload\xc0") + b"\n"
        self.link_map.write_bytes(raw)
        self.policy["map_sha256"] = digest(raw)
        result = self.inspect()
        self.assertEqual(result["inputs"][str(self.obj)]["live_symbol_bytes"], 0x10)
        self.assertEqual(result["map_sha256"], digest(raw))

    def test_refuses_a_blank_line_inside_the_symbol_table(self):
        self.change_map(self.map_text.replace("_main\n", "_main\n\n"))
        with self.assertRaisesRegex(DistributionError, "unexpected blank line"):
            self.inspect()

    def test_requires_utf8_object_paths(self):
        raw = self.map_text.encode().replace(b"main.o.export", b"\xc0.o.export")
        self.link_map.write_bytes(raw)
        self.policy["map_sha256"] = digest(raw)
        with self.assertRaises(UnicodeDecodeError):
            self.inspect()

    def test_refuses_unreviewed_and_changed_inputs(self):
        reviewed = self.policy["inputs"].pop(str(self.archive))
        with self.assertRaisesRegex(DistributionError, "unreviewed link inputs: .*libgmp"):
            self.inspect()
        self.policy["inputs"][str(self.archive)] = reviewed
        self.archive.write_bytes(b"!<arch>\nother contents")
        with self.assertRaisesRegex(DistributionError, "reviewed digest: .*libgmp"):
            self.inspect()
        self.archive.write_bytes(b"!<thin>\nexternal member names")
        self.policy["inputs"][str(self.archive)] = digest(self.archive.read_bytes())
        with self.assertRaisesRegex(DistributionError, "archive has external members"):
            self.inspect()

    def test_resolves_relative_link_paths_from_the_reviewed_build_directory(self):
        self.change_map(self.map_text.replace(str(self.image.parent) + "/", "./"))
        report = self.inspect()
        self.assertEqual(report["build_output"], str(self.image))
        self.assertEqual(set(report["inputs"]), {str(self.obj), str(self.archive)})
        self.policy["build_directory"] = str(self.image.parent / "wrong-directory")
        with self.assertRaisesRegex(DistributionError, "map output or architecture differs"):
            self.inspect()

    def test_resolves_symbolic_directories_before_parent_components(self):
        root = self.image.parent
        destination = root / "other" / "subdirectory"
        destination.mkdir(parents=True)
        (destination.parent / self.obj.name).write_bytes(b"different object")
        (root / "alias").symlink_to(destination, target_is_directory=True)
        self.change_map(self.map_text.replace(str(self.obj), "alias/../" + self.obj.name))
        with self.assertRaisesRegex(DistributionError, "unreviewed link inputs: .*other/main"):
            self.inspect()

    def test_requires_matching_policy_map_and_image(self):
        with self.assertRaisesRegex(DistributionError, "policy digest differs"):
            self.inspect(pin="0" * 64)
        self.link_map.write_text(self.map_text.replace("_unused", "_replaced"))
        with self.assertRaisesRegex(DistributionError, "map differs from the reviewed digest"):
            self.inspect()
        self.change_map(self.map_text)
        self.image.write_bytes(self.image.read_bytes() + b"different bytes")
        with self.assertRaisesRegex(DistributionError, "link file differs from the reviewed digest"):
            self.inspect()
        self.policy["image_sha256"] = digest(self.image.read_bytes())
        self.change_map(self.map_text.replace("# Arch: arm64", "# Arch: x86_64"))
        with self.assertRaisesRegex(DistributionError, "map output or architecture differs"):
            self.inspect()
        self.policy["target"] = "x86_64-apple-darwin"
        with self.assertRaisesRegex(DistributionError, "target-native Mach-O"):
            self.inspect()

    def test_rejects_out_of_range_object_indices_and_truncated_maps(self):
        self.change_map(self.map_text.replace("[  2] ___gmpz_add", "[  4] ___gmpz_add"))
        with self.assertRaisesRegex(DistributionError, "unknown object"):
            self.inspect()
        self.change_map(self.map_text.split("# Symbols:")[0])
        with self.assertRaisesRegex(DistributionError, "missing live link map symbol table"):
            self.inspect()


class PackageTests(unittest.TestCase):
    def setUp(self):
        self.tracked = fixture_files()
        self.candidate = {"commit": "1" * 40, "tree": "2" * 40, "clean": True}
        self.package = {name: file for name, file in self.tracked.items()
                        if not name.startswith("research/")}
        self.package.update({"Cargo.toml": File(b"normalized manifest"),
                             "Cargo.toml.orig": self.tracked["Cargo.toml"],
                             "Cargo.lock": File(b"generated lock"),
                             ".cargo_vcs_info.json": File(json.dumps(
                                 {"git": {"sha1": self.candidate["commit"]}, "path_in_vcs": ""}).encode())})

    def test_manifest_drives_counts_and_research_exclusion_is_explicit(self):
        record = check_package(self.package, self.tracked, list(self.package), self.candidate)
        self.assertEqual(record["upstream_files"], 1)
        self.assertEqual(record["translation_files"], 2)
        self.assertEqual(record["excluded_tracked_files"], ["research/semantic-kernel/Cargo.toml"])

    def test_missing_notice_cannot_be_hidden_by_package_listing(self):
        for name in ["NOTICE", "corpus/NOTICE", "corpus/upstream/fixture/LICENSE",
                     "corpus/fixture/case/main.qli"]:
            package = dict(self.package)
            del package[name]
            with self.subTest(name=name), self.assertRaises(DistributionError):
                check_package(package, self.tracked, list(package), self.candidate)

    def test_corrupt_upstream_and_modified_translation_rejected(self):
        for name in ["corpus/upstream/fixture/LICENSE", "corpus/fixture/case/kernel.qli"]:
            package = dict(self.package, **{name: File(b"changed")})
            with self.subTest(name=name), self.assertRaises(DistributionError):
                check_package(package, self.tracked, list(package), self.candidate)
        files = fixture_files()
        files["corpus/upstream/fixture/LICENSE"] = File(b"corrupt")
        with self.assertRaises(DistributionError):
            license_inventory(files)

    def test_dirty_or_wrong_commit_package_rejected(self):
        for vcs in [{"git": {"sha1": "3" * 40}},
                    {"git": {"sha1": self.candidate["commit"], "dirty": True}}]:
            package = dict(self.package)
            package[".cargo_vcs_info.json"] = File(json.dumps(vcs).encode())
            with self.subTest(vcs=vcs), self.assertRaises(DistributionError):
                check_package(package, self.tracked, list(package), self.candidate)

    def test_generated_metadata_mode_and_vcs_subdirectory_rejected(self):
        for name in ["Cargo.toml", "Cargo.lock", ".cargo_vcs_info.json", "Cargo.toml.orig"]:
            package = dict(self.package)
            package[name] = File(package[name].data, 0o777)
            with self.subTest(name=name), self.assertRaises(DistributionError):
                check_package(package, self.tracked, list(package), self.candidate)
        package = dict(self.package)
        package[".cargo_vcs_info.json"] = File(json.dumps(
            {"git": {"sha1": self.candidate["commit"]}, "path_in_vcs": "nested"}).encode())
        with self.assertRaises(DistributionError):
            check_package(package, self.tracked, list(package), self.candidate)

    def test_normalized_package_identity_license_dependencies_cannot_change(self):
        original = {"name": "qleisli-core", "version": "0.1.9", "license": "Apache-2.0",
                    "dependencies": [], "edition": "2024", "rust_version": "1.85"}
        compare_package_metadata(original, dict(original, manifest_path="different/path"))
        for key, value in [("name", "other"), ("version", "0.2.0"), ("license", "proprietary"),
                           ("dependencies", [{"name": "injected"}]), ("rust_version", "1.99"),
                           ("features", {"default": ["changed"]}),
                           ("readme", "wrong.md"), ("documentation", "https://example.invalid"),
                           ("keywords", ["wrong"]), ("categories", ["wrong"])]:
            with self.subTest(key=key), self.assertRaises(DistributionError):
                compare_package_metadata(original, dict(original, **{key: value}))

    def test_targets_preserve_relative_paths_and_build_options(self):
        original = {"manifest_path": "/candidate/Cargo.toml", "targets": [
            {"name": "core", "kind": ["lib"], "crate_types": ["lib"], "test": True,
             "src_path": "/candidate/src/lib.rs"}]}
        packaged = {"manifest_path": "/package/Cargo.toml", "targets": [
            dict(original["targets"][0], src_path="/package/src/lib.rs")]}
        compare_package_metadata(original, packaged)
        for mutation in [{"src_path": "/package/other.rs"}, {"test": False},
                         {"required-features": ["never-enabled"]}]:
            changed = dict(packaged, targets=[dict(packaged["targets"][0], **mutation)])
            with self.subTest(mutation=mutation), self.assertRaises(DistributionError):
                compare_package_metadata(original, changed)

    def test_untracked_content_and_missing_list_entry_rejected(self):
        package = dict(self.package, unexpected=File(b"injected"))
        with self.assertRaises(DistributionError):
            check_package(package, self.tracked, list(package), self.candidate)
        with self.assertRaises(DistributionError):
            check_package(self.package, self.tracked, ["Cargo.toml"], self.candidate)


class CandidateTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name)
        self.root = self.base / "repository"
        self.root.mkdir()
        self.run_git("init", "-q")
        self.run_git("config", "user.name", "Distribution test")
        self.run_git("config", "user.email", "distribution-test@example.invalid")
        (self.root / "file").write_bytes(b"candidate\r\n")
        (self.root / ".gitignore").write_text("ignored\n")
        self.run_git("add", ".")
        self.run_git("-c", "commit.gpgsign=false", "commit", "-qm", "fixture")

    def run_git(self, *args):
        return subprocess.check_output(["git", "-C", str(self.root), *args], stderr=subprocess.PIPE)

    def test_clean_commit_and_git_archive_keep_exact_bytes(self):
        candidate = clean_candidate(self.root)
        self.assertTrue(candidate["clean"])
        tracked = tracked_files(self.root, candidate["commit"])
        self.assertEqual(tracked["file"].data, b"candidate\r\n")
        archive = self.base / "source.tar"
        archive.write_bytes(self.run_git("-c", "tar.umask=0022", "archive", "--format=tar", "HEAD"))
        self.assertEqual(read_archive(archive, expected=tracked), tracked)

    def test_unstaged_staged_and_untracked_candidates_rejected(self):
        (self.root / "file").write_text("modified")
        with self.assertRaises(DistributionError):
            clean_candidate(self.root)
        self.run_git("add", "file")
        with self.assertRaises(DistributionError):
            clean_candidate(self.root)
        self.run_git("-c", "commit.gpgsign=false", "commit", "-qm", "next")
        (self.root / "untracked").write_text("untracked")
        with self.assertRaises(DistributionError):
            clean_candidate(self.root)

    def test_ignored_build_files_are_not_source_archive_contents(self):
        (self.root / "ignored").write_text("build output")
        candidate = clean_candidate(self.root)
        self.assertNotIn("ignored", tracked_files(self.root, candidate["commit"]))

    def test_dirty_validation_reports_failure_without_running_builds(self):
        (self.root / "untracked").write_text("dirty")
        destination = self.base / "report.json"
        report = validate(self.root, destination)
        self.assertEqual(report["status"], "failed")
        self.assertFalse(report["candidate"]["clean"])
        self.assertEqual(report["commands"], [])
        self.assertEqual(report["work"],
                         {"path": None, "status": "not-created", "keep_requested": False})
        self.assertEqual(json.loads(destination.read_text()), report)

    def test_report_inside_checkout_or_existing_report_rejected(self):
        with self.assertRaises(DistributionError):
            validate(self.root, self.root / "report.json")
        destination = self.base / "report.json"
        destination.write_text("keep old record")
        with self.assertRaises(DistributionError):
            validate(self.root, destination)
        self.assertEqual(destination.read_text(), "keep old record")


class SyntheticCommands:
    """Tiny command outputs exercising validate, its archives and real log writer.

    Git uses the local fixture repository. Cargo, Rust and client executions
    are simulated; no real compiler, installer or Lean process is started.
    """

    def __init__(self, root, fail=False, fail_package=False):
        self.root, self.fail, self.fail_package = root, fail, fail_package
        self.real_run = subprocess.run
        self.target_paths = set()
        self.installed = None
        self.crate_bytes = None
        self.files = tracked_files(root, "HEAD")
        self.package = {name: file for name, file in self.files.items()
                        if not name.startswith("research/")}
        self.package.update({"Cargo.toml": File(b"normalized manifest"),
                             "Cargo.toml.orig": self.files["Cargo.toml"],
                             "Cargo.lock": File(b"generated lock"),
                             ".cargo_vcs_info.json": File(json.dumps({
                                 "git": {"sha1": clean_candidate(root)["commit"]},
                                 "path_in_vcs": ""}).encode())})

    def __call__(self, argv, **kwargs):
        argv = [str(arg) for arg in argv]
        if argv[0] == "git":
            return self.real_run(argv, **kwargs)
        cwd = Path(kwargs["cwd"])
        output, error, exit_code = b"synthetic command passed\n", b"", 0
        if "--target-dir" in argv:
            target = Path(argv[argv.index("--target-dir") + 1])
            target.mkdir(parents=True, exist_ok=True)
            (target / "synthetic-build-output").write_bytes(b"small scratch\n")
            self.target_paths.add(target)
        if argv[:2] == ["cargo", "metadata"]:
            research = "--manifest-path" in argv
            manifest = cwd / ("research/semantic-kernel/Cargo.toml" if research else "Cargo.toml")
            output = json.dumps({"packages": [{"manifest_path": str(manifest),
                "name": "research" if research else "qleisli", "version": "0.0.0-synthetic",
                "license": "Apache-2.0", "publish": []}]}).encode()
        elif argv[:2] == ["cargo", "package"]:
            if "--list" in argv:
                output = ("\n".join(self.package) + "\n").encode()
            else:
                destination = target / "package" / "qleisli-0.0.0-synthetic.crate"
                destination.parent.mkdir(parents=True, exist_ok=True)
                with tarfile.open(destination, "w:gz") as archive:
                    for name, file in self.package.items():
                        entry = tarfile.TarInfo("qleisli-0.0.0-synthetic/" + name)
                        entry.size, entry.mode = len(file.data), file.mode
                        archive.addfile(entry, io.BytesIO(file.data))
                self.crate_bytes = destination.read_bytes()
                if self.fail_package:
                    error, exit_code = b"synthetic package verification failure\n", 23
        elif argv[:2] == ["cargo", "install"]:
            self.installed = Path(argv[argv.index("--root") + 1])
            (self.installed / "bin").mkdir(parents=True)
            executable = "qleisli.exe" if os.name == "nt" else "qleisli"
            (self.installed / "bin" / executable).write_bytes(b"synthetic executable\n")
        elif len(argv) > 1 and Path(argv[1]).name == "check_installation.py":
            output = json.dumps({"package": "qleisli", "version": "0.0.0-synthetic",
                                 "checks": ["synthetic-only"]}).encode()
        if self.fail and "--all-targets" in argv and (argv[:2] == ["cargo", "test"]
                or (len(argv) > 1 and Path(argv[1]).name == 'run_kernel_tests.py')):
            output, error, exit_code = b"synthetic partial stdout\n", b"synthetic test failure\n", 23
        kwargs["stdout"].write(output)
        kwargs["stderr"].write(error)
        return subprocess.CompletedProcess(argv, exit_code)


class ScratchTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.base = Path(self.temporary.name).resolve()
        self.root = self.base / "repository"
        files = {name: File(b"synthetic source\n") for name in SOURCE_ROOTS}
        files.update(fixture_files())
        extract_checked(files, self.root)
        for args in [("init", "-q"), ("config", "user.name", "Distribution test"),
                     ("config", "user.email", "distribution-test@example.invalid"),
                     ("add", "."), ("-c", "commit.gpgsign=false", "commit", "-qm", "fixture")]:
            subprocess.run(["git", "-C", str(self.root), *args], check=True,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)

    def run_validation(self, *, fail=False, fail_package=False, **kwargs):
        driver = SyntheticCommands(self.root, fail, fail_package)
        destination = self.base / "report.json"
        with patch.object(check_distribution.subprocess, "run", driver):
            report = validate(self.root, destination, **kwargs)
        self.assertEqual(json.loads(destination.read_text()), report)
        return report, driver

    def assert_durable_evidence(self, report):
        artifacts = Path(report["artifacts"])
        self.assertTrue(artifacts.is_dir())
        for key in ["crate", "source_archive"]:
            record = report[key]
            path = Path(record["path"])
            self.assertEqual(path.parent, artifacts)
            self.assertEqual(digest(path.read_bytes()), record["sha256"])
        for command in report["commands"]:
            self.assertTrue(Path(command["stdout"]).is_file())
            self.assertTrue(Path(command["stderr"]).is_file())

    def test_success_removes_owned_work_preserving_evidence(self):
        report, driver = self.run_validation()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["work"]["status"], "removed")
        work = Path(report["work"]["path"])
        self.assertFalse(work.exists())
        self.assertEqual(len(driver.target_paths), 5)
        self.assertTrue(all(path.is_relative_to(work) and not path.exists()
                            for path in driver.target_paths))
        self.assertTrue(driver.installed.is_relative_to(work))
        self.assertEqual(report["cargo_target"]["ownership"], "validator")
        production = next(row for row in report['commands'] if 'run_rust_tests.py' in ' '.join(row['argv']))
        argv = production['argv']
        self.assertEqual(Path(production['cwd']), work / 'source')
        self.assertEqual(Path(argv[1]), work / 'source/scripts/run_kernel_tests.py')
        self.assertIn('--offline', argv)
        self.assertIn('--all-targets', argv)
        self.assertEqual(argv[argv.index('--workers') + 1], '2')
        self.assertEqual(Path(argv[argv.index('--record') + 1]), Path(report['artifacts']) / 'logs/source-production/record.json')
        self.assert_durable_evidence(report)

    def test_hosted_package_report_is_partial_and_keeps_independent_checks(self):
        report, driver = self.run_validation(package_only=True)
        self.assertEqual((report['version'], report['status']), (2, 'package-passed'))
        self.assertEqual(len(driver.target_paths), 4)
        self.assertNotIn('archive_rust', report)
        argv = [' '.join(row['argv']) for row in report['commands']]
        self.assertFalse(any('run_rust_tests.py' in command for command in argv))
        for command in ('cargo package', 'cargo rustdoc', 'test --offline --locked --doc',
                        'cargo install', 'check_installation.py', 'research/semantic-kernel/Cargo.toml'):
            self.assertTrue(any(command in row for row in argv), command)
        self.assert_durable_evidence(report)

    def test_failure_removes_owned_work_preserving_failure_and_evidence(self):
        report, _ = self.run_validation(fail=True)
        self.assertEqual(report["status"], "failed")
        self.assertIn("command failed (23)", report["error"])
        self.assertEqual(report["work"]["status"], "removed")
        self.assertFalse(Path(report["work"]["path"]).exists())
        self.assertEqual(Path(report["commands"][-1]["stderr"]).read_bytes(),
                         b"synthetic test failure\n")
        self.assert_durable_evidence(report)

    def test_crate_size_is_informational(self):
        report, driver = self.run_validation()
        self.assertEqual(report["status"], "passed")
        self.assertEqual(report["crate"]["size_bytes"], len(driver.crate_bytes))
        self.assertNotIn("max_size_bytes", report["crate"])
        self.assertEqual(Path(report["crate"]["path"]).read_bytes(), driver.crate_bytes)
        self.assert_durable_evidence(report)

    def test_failed_package_preserves_unverified_crate_before_cleanup(self):
        report, driver = self.run_validation(fail_package=True)
        self.assertEqual(report["status"], "failed")
        self.assertIn("command failed (23)", report["error"])
        self.assertEqual(report["work"]["status"], "removed")
        self.assertFalse(Path(report["work"]["path"]).exists())
        self.assertNotIn("crate", report)
        record = report["unverified_crate"]
        archive = Path(record["path"])
        self.assertEqual(archive.parent, Path(report["artifacts"]))
        self.assertEqual(digest(archive.read_bytes()), record["sha256"])
        self.assertEqual(archive.read_bytes(), driver.crate_bytes)
        self.assertEqual(record["cargo_verification"], "failed")
        self.assertEqual(record["candidate_binding"], "not-verified")
        self.assertFalse(archive.with_suffix(".crate.partial").exists())
        self.assertTrue(Path(report["source_archive"]["path"]).is_file())
        self.assertEqual(Path(report["commands"][-1]["stderr"]).read_bytes(),
                         b"synthetic package verification failure\n")

    def test_partial_copy_failure_preserves_sole_crate_and_original_failure(self):
        real_open = Path.open

        class FailedWrite:
            def __init__(self, handle):
                self.handle = handle

            def __enter__(self):
                return self

            def __exit__(self, *_):
                self.handle.close()

            def write(self, data):
                self.handle.write(data[:7])
                self.handle.flush()
                raise OSError("synthetic artifact storage full")

        def open_path(path, *args, **kwargs):
            handle = real_open(path, *args, **kwargs)
            if path.name.endswith(".crate.partial") and args == ("xb",):
                return FailedWrite(handle)
            return handle

        for fail_package in [False, True]:
            with self.subTest(fail_package=fail_package):
                with patch.object(Path, "open", open_path):
                    report, _ = self.run_validation(fail_package=fail_package)
                self.assertEqual(report["status"], "failed")
                self.assertEqual(report["work"]["status"], "retained")
                self.assertEqual(report["work"]["retention_reason"], "artifact-preservation-failed")
                self.assertFalse(report["work"]["keep_requested"])
                self.assertIn("command failed (23)" if fail_package else "synthetic artifact storage full",
                              report["error"])
                self.assertIn("synthetic artifact storage full", report["artifact_preservation_error"])
                self.assertNotIn("crate", report)
                self.assertNotIn("unverified_crate", report)
                original = Path(report["unretained_crate_path"])
                self.assertTrue(original.is_file())
                artifacts = Path(report["artifacts"])
                self.assertFalse((artifacts / original.name).exists())
                partial = artifacts / (original.name + ".partial")
                self.assertEqual(partial.read_bytes(), original.read_bytes()[:7])
                self.assertTrue(Path(report["source_archive"]["path"]).is_file())
                (self.base / "report.json").unlink()

    def test_failed_crate_preservation_keeps_external_target_without_retaining_work(self):
        target = self.base / "external-target"
        target.mkdir()
        (target / "sentinel").write_bytes(b"caller owned\n")
        with patch.object(check_distribution, "retain_crate",
                          side_effect=OSError("synthetic artifact storage full")):
            report, _ = self.run_validation(fail_package=True, target_dir=target)
        self.assertEqual(report["status"], "failed")
        self.assertIn("command failed (23)", report["error"])
        self.assertIn("synthetic artifact storage full", report["artifact_preservation_error"])
        self.assertEqual(report["work"]["status"], "removed")
        self.assertNotIn("retention_reason", report["work"])
        self.assertEqual((target / "sentinel").read_bytes(), b"caller owned\n")
        self.assertTrue(Path(report["unretained_crate_path"]).is_file())

    def test_keep_work_retains_success_and_failure(self):
        for fail in [False, True]:
            with self.subTest(fail=fail):
                report, driver = self.run_validation(fail=fail, keep_work=True)
                self.assertEqual(report["status"], "failed" if fail else "passed")
                self.assertEqual(report["work"]["status"], "retained")
                self.assertTrue(report["work"]["keep_requested"])
                work = Path(report["work"]["path"])
                self.assertTrue((work / "source").is_dir())
                self.assertTrue((work / "packaged-source").is_dir())
                self.assertTrue(driver.installed.is_dir())
                self.assertTrue(all(path.is_dir() for path in driver.target_paths))
                self.assert_durable_evidence(report)
                (self.base / "report.json").unlink()

    def test_caller_target_sentinel_and_build_outputs_survive_both_paths(self):
        target = self.base / "external-target"
        target.mkdir()
        sentinel = target / "sentinel"
        sentinel.write_bytes(b"caller owned\n")
        for fail in [False, True]:
            with self.subTest(fail=fail):
                report, driver = self.run_validation(fail=fail, target_dir=target)
                self.assertEqual(report["status"], "failed" if fail else "passed")
                self.assertEqual(report["work"]["status"], "removed")
                self.assertEqual(report["cargo_target"], {"path": str(target), "ownership": "caller"})
                self.assertEqual(sentinel.read_bytes(), b"caller owned\n")
                self.assertTrue(all(path.is_relative_to(target) and path.is_dir()
                                    for path in driver.target_paths))
                self.assert_durable_evidence(report)
                (self.base / "report.json").unlink()

    def test_cleanup_error_fails_success_and_preserves_original_failure(self):
        for fail in [False, True]:
            with self.subTest(fail=fail):
                with patch.object(check_distribution.shutil, "rmtree",
                                  side_effect=OSError("synthetic cleanup denied")):
                    report, _ = self.run_validation(fail=fail)
                self.assertEqual(report["status"], "failed")
                self.assertEqual(report["work"]["status"], "cleanup-failed")
                self.assertIn("synthetic cleanup denied", report["cleanup_error"])
                self.assertIn("command failed (23)" if fail else "cleanup failed", report["error"])
                self.assertTrue(Path(report["work"]["path"]).exists())
                self.assert_durable_evidence(report)
                (self.base / "report.json").unlink()

    def test_cli_keep_work_reaches_real_validation(self):
        destination = self.base / "report.json"
        driver = SyntheticCommands(self.root)
        with patch.object(check_distribution.subprocess, "run", driver), \
                patch.object(sys, "argv", ["check_distribution.py", "--root", str(self.root),
                                          "--report", str(destination), "--keep-work"]), \
                patch("sys.stdout", new_callable=io.StringIO):
            self.assertEqual(check_distribution.main(), 0)
        report = json.loads(destination.read_text())
        self.assertEqual(report["work"]["status"], "retained")
        self.assertTrue(Path(report["work"]["path"]).is_dir())

    def test_cli_reports_both_command_and_cleanup_failures(self):
        destination = self.base / "report.json"
        driver = SyntheticCommands(self.root, fail=True)
        with patch.object(check_distribution.subprocess, "run", driver), \
                patch.object(check_distribution.shutil, "rmtree",
                             side_effect=OSError("synthetic cleanup denied")), \
                patch.object(sys, "argv", ["check_distribution.py", "--root", str(self.root),
                                          "--report", str(destination)]), \
                patch("sys.stdout", new_callable=io.StringIO), \
                patch("sys.stderr", new_callable=io.StringIO) as stderr:
            self.assertEqual(check_distribution.main(), 1)
        self.assertIn("command failed (23)", stderr.getvalue())
        self.assertIn("synthetic cleanup denied", stderr.getvalue())
        report = json.loads(destination.read_text())
        self.assertEqual(report["status"], "failed")
        self.assertEqual(report["work"]["status"], "cleanup-failed")


if __name__ == "__main__":
    unittest.main()
