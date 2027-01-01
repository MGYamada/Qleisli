#!/usr/bin/env python3
"""Native candidate identity controls for #497 and #858. All records are synthetic.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import contextlib
import copy
import io
import os
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import macos_distribution as dist
import notarize_macos_package as install
from check_maintained_support import support_pin
from check_ratification_packet import PacketError, ROOT
from check_release_ready import digest
from test_check_release_ready import encoded, next_approval, next_owner_comment


def mac_inputs(source, tree, version=dist.VERSION):
    records = {}
    for index, target in enumerate(dist.TARGETS, 1):
        identifier, path = dist.rehearsal_component(target, version)
        records[target] = dict(
            target=target, identifier=identifier, install_location=path,
            source_commit=source, source_tree=tree, product_version=version,
            minimum_macos="15.0", run_id=str(index), artifact_id=index, attempt="1",
            checker=dict(sha256=digest(target.encode()), size=5, mode="100755"),
            artifact=dict(sha256=digest((target + ".zip").encode()), size=7),
            gmp=dict(header_sha256="c" * 64, library_sha256="d" * 64, receipt_sha256="e" * 64))
    return records


class DistributionInputs(unittest.TestCase):
    def setUp(self):
        self.records = mac_inputs("a" * 40, "b" * 40)

    def test_versioned_locations_and_both_architectures(self):
        with patch.object(dist, "read_file", return_value=encoded(self.records)):
            for target, selection in self.records.items():
                result = dist.signing_input(selection)
                self.assertEqual(result["install_location"], "/Library/Qleisli/0.3.3")
                self.assertEqual(result["identifier"],
                                 "io.github.mgyamada.qleisli." + dist.TARGETS[target].replace("_", "-"))
                component = dict(identifier=result["identifier"], version="0.3.3")
                product = dict(target=target, component=component, minimum_macos="15.0",
                               install_location=result["install_location"])
                dist.check_product(product, target, "0.3.3")
                for changes in (dict(component=dict(component, version="0.3.2")),
                                dict(install_location=selection["install_location"]),
                                dict(install_location="/Library/Qleisli/0.3.2"),
                                dict(component=dict(component, identifier=selection["identifier"])),
                                dict(target="other"), dict(minimum_macos="14.0")):
                    with self.assertRaises(PacketError):
                        dist.check_product(product | changes, target, "0.3.3")
                for wrong in ("0.3.2", "0.4.0", None):
                    with self.assertRaises(PacketError):
                        dist.check_product(product, target, wrong)
                for field in ("artifact", "checker", "gmp", "source_commit", "source_tree", "identifier", "target"):
                    with self.subTest(field=field), self.assertRaises((PacketError, KeyError)):
                        dist.signing_input(selection | {field: "changed"})
                with self.assertRaises(PacketError):
                    dist.signing_input(result)

    def test_neither_product_can_select_the_other_version(self):
        for target in self.records:
            previous = dist.previous.reviewed(target)
            self.assertEqual(dist.signing_input(previous), dist.previous.signing_input(previous))
            with self.assertRaises(PacketError):
                dist.signing_input(self.records[target] | {"product_version": "0.3.2"})

    def test_unpaired_mixed_or_malformed_review_is_refused(self):
        first, second = self.records
        for change in (lambda r: r.pop(second),
                       lambda r: r[first].update(source_commit="0" * 40),
                       lambda r: r[first].update(source_tree="0" * 40),
                       lambda r: r[first].update(product_version="0.3.2"),
                       lambda r: r[second].update(run_id=r[first]["run_id"]),
                       lambda r: r[second].update(artifact_id=r[first]["artifact_id"]),
                       lambda r: r[first].update(artifact_id=True),
                       lambda r: r[first].update(attempt="0"),
                       lambda r: r[first]["checker"].update(mode="100644"),
                       lambda r: r[first]["artifact"].update(size=1.0),
                       lambda r: r[first]["gmp"].pop("library_sha256"),
                       lambda r: r[first].update(extra="unreviewed")):
            records = copy.deepcopy(self.records)
            change(records)
            with self.assertRaises(PacketError):
                dist.unsigned_inputs(encoded(records))

    def test_preflight_precedes_the_protected_job(self):
        workflow = (ROOT / ".github/workflows/macos-signing-rehearsal.yml").read_text()
        before, after = workflow.split("  sign-and-notarize:\n")
        self.assertIn("github.ref_protected", before)
        self.assertIn('test "$INSTALL" = true', before)
        self.assertIn('[[ "$RECIPIENT" =~ ^[0-9a-f]{64}$ ]]', before)
        self.assertIn('scripts/macos_distribution.py --selection "$evidence" --approval-commit "$APPROVAL"', before)
        self.assertIn("needs: select-unsigned", after)
        self.assertIn("environment: macos-release-signing", after)
        self.assertIn('--distribution-version "$(jq -er .product_version "$work/staged/selection.json")"', after)
        self.assertNotIn("contents: write", workflow)

    def test_real_install_parser_accepts_both_versions_and_keeps_modes_exclusive(self):
        fixed = ["notarize_macos_package.py", "verify-installed", "--offline-first-use",
                 "--legacy-kernel", "legacy", "--archive", "stapled-distribution.pkg", "--sha256", "a" * 64,
                 "--team", "TESTTEAM01", "--target", "aarch64-apple-darwin", "--minimum-macos", "15.0"]
        for version in (None, "0.3.2", "0.3.3", "0.3.4", "0.3.5", "0.3.6"):
            argv = fixed + ["--install-distribution"]
            if version:
                argv.extend(["--distribution-version", version])
            with patch("sys.argv", argv), patch.object(install, "verify_installation", return_value={}) as verify, \
                 contextlib.redirect_stdout(io.StringIO()):
                install.main()
            verify.assert_called_once()
            args = verify.call_args.args[0]
            self.assertTrue(args.install_distribution and args.offline_first_use)
            self.assertFalse(args.install_rehearsal)
            self.assertEqual(args.distribution_version, version or "0.3.2")
        for extra in (["--install-distribution", "--install-rehearsal"],
                      ["--distribution-version", "0.3.3"],
                      ["--install-rehearsal", "--distribution-version", "0.3.3"],
                      ["--install-distribution", "--distribution-version", "0.4.0"]):
            with patch("sys.argv", fixed + extra), patch.object(install, "verify_installation") as verify, \
                 contextlib.redirect_stderr(io.StringIO()), self.assertRaises(SystemExit) as failure:
                install.main()
            self.assertEqual(failure.exception.code, 2)
            verify.assert_not_called()


class ReviewedInputs(unittest.TestCase):
    version = "0.3.3"
    label = "v033"

    def git(self, *args):
        return subprocess.check_output(["git", "-c", "user.name=Fixture", "-c", "user.email=test@example.invalid",
                                        "-c", "commit.gpgSign=false", *args], cwd=self.root).decode().strip()

    def commit(self, files):
        for name, data in files.items():
            path = self.root / name
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(data)
        self.git("add", ".")
        self.git("commit", "--quiet", "-m", "synthetic inputs")
        return self.git("rev-parse", "HEAD")

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name).resolve()
        self.enterContext(patch.dict(os.environ, {k: v for k, v in os.environ.items()
                                                   if not k.startswith("GIT_")}, clear=True))
        self.git("init", "-q")
        self.profile = dist.PROFILES[self.version]
        self.input_path = dist.input_path(self.version)
        pin = (ROOT / self.profile.PIN).read_bytes()
        source = self.commit({"Cargo.toml": f'[package]\nname="qleisli"\nversion="{self.version}"\npublish=false\n'.encode(),
                              self.profile.PIN: pin})
        tree = self.git("rev-parse", "HEAD^{tree}")
        self.rows = mac_inputs(source, tree, self.version)
        self.inputs = encoded(self.rows)
        text = b"Release qualification stages\n"
        self.scope = dict(source_tree=tree, support_pair=support_pin(pin, self.version),
                          macos_inputs=dict(path=self.input_path, sha256=digest(self.inputs)),
                          review=dict(path=self.profile.REVIEW, sha256=digest(text)))
        if self.version in ("0.3.5", "0.3.6"):
            self.scope["distribution"] = dict(unsigned_rehearsals={
                target: dict(run_id=int(item["run_id"]), attempt=1, artifact_id=item["artifact_id"],
                             zip_sha256=item["artifact"]["sha256"],
                             executables={"qleisli-kernel": item["checker"]["sha256"]})
                for target, item in self.rows.items()})
        requirements = encoded(dict(format=f"qleisli.{self.label}-release-requirements", version=1, product_version=self.version,
                                    candidate=source, lineage="independent-review", scope=self.scope))
        self.base = self.commit({self.input_path: self.inputs, self.profile.REVIEW: text,
                                 self.profile.REQUIREMENTS: requirements})
        decision = dict(next_approval(self.base, requirements), product_version=self.version,
                        record="https://github.com/MGYamada/Qleisli/issues/858#issuecomment-1")
        self.approval = self.commit({self.profile.APPROVAL: encoded(decision)})
        self.comment = next_owner_comment(decision)
        self.comment["issue_url"] = "https://api.github.com/repos/MGYamada/Qleisli/issues/858"
        self.selected = [{key: record[key] for key in dist.SELECTED} for record in self.rows.values()]

    def test_owner_authority_and_both_unsigned_inputs(self):
        for item in self.selected:
            r = dist.preflight(item, self.approval, root=self.root, api=lambda _: encoded(self.comment))
            self.assertEqual(r["macos_inputs"], self.scope["macos_inputs"])
            self.assertEqual(r["candidate"], item["source_commit"])
            self.assertEqual(r["requirements_base"], self.base)
        item = self.selected[0]
        with self.assertRaisesRegex(PacketError, "does not approve"):
            dist.preflight(item, self.approval, root=self.root,
                           api=lambda _: encoded(dict(self.comment, body="different release")))
        for change in (dict(run_id="2"), dict(artifact_id=True), dict(artifact_id=1.0),
                       dict(source_commit=self.base), dict(artifact=self.selected[1]["artifact"])):
            with self.assertRaisesRegex(PacketError, f"unexpected v{self.version}"):
                dist.preflight(item | change, self.approval, root=self.root, api=self.fail)
        with self.assertRaises(PacketError):
            dist.preflight(item, "HEAD", root=self.root, api=self.fail)
        self.git("checkout", "--quiet", "--detach", self.base)
        with self.assertRaises(PacketError):
            dist.preflight(item, self.approval, root=self.root, api=self.fail)

    def test_updated_other_architecture_still_needs_fresh_review(self):
        self.rows[self.selected[1]["target"]]["gmp"]["header_sha256"] = "0" * 64
        self.commit({self.input_path: encoded(self.rows)})
        with self.assertRaisesRegex(PacketError, "differ from"):
            dist.preflight(self.selected[0], self.approval, root=self.root, api=self.fail)


class ReviewedInputs034(ReviewedInputs):
    version = "0.3.4"
    label = "v034"

    def test_staged_inputs_are_isolated_from_prior_approvals_and_prefixes(self):
        with patch.object(dist, "read_file", return_value=self.inputs) as read:
            for target, entry in self.rows.items():
                product = dist.signing_input(entry)
                read.assert_called_with(ROOT, f"release/v{self.version}-unsigned-macos.json")
                self.assertEqual(product["install_location"], f"/Library/Qleisli/{self.version}")
                product["component"] = dict(version=self.version, identifier=product["identifier"])
                dist.check_product(product, target, self.version)
                with self.assertRaises(PacketError):
                    dist.check_product(product, target, "0.3.3")
                with self.assertRaises(PacketError):
                    dist.signing_input(entry | {"product_version": "0.3.3"})


class ReviewedInputs035(ReviewedInputs034):
    version = "0.3.5"
    label = "v035"
    previous = "0.3.4"

    def test_later_controller_with_identical_bytes_is_not_the_approval_commit(self):
        controller = self.commit({"controller.txt": b"later controller\n"})
        with self.assertRaisesRegex(PacketError, f"original v{self.version}"):
            dist.preflight(self.selected[0], controller, root=self.root, api=self.fail)
        for item in self.selected:
            result = dist.preflight(item, self.approval, root=self.root, api=lambda _: encoded(self.comment))
            self.assertEqual(result["approval_commit"], self.approval)

    def test_both_rows_match_the_approved_host_inventory(self):
        for target in self.rows:
            for field, wrong in (("run_id", True), ("attempt", 1.0), ("artifact_id", 9),
                                 ("zip_sha256", "a" * 64), ("executables", {"qleisli-kernel": "f" * 64})):
                with self.subTest(target=target, field=field), self.assertRaisesRegex(PacketError, "host rehearsal"):
                    scope = copy.deepcopy(self.scope)
                    scope["distribution"]["unsigned_rehearsals"][target][field] = wrong
                    dist.check_rehearsals(self.rows, scope)

    def test_the_controller_cannot_replace_approval_or_review_bytes(self):
        for name in (self.profile.APPROVAL, self.profile.REVIEW, self.profile.REQUIREMENTS):
            path = self.root / name
            original = path.read_bytes()
            path.write_bytes(original + b"\n")
            with self.subTest(name=name), self.assertRaisesRegex(PacketError, "controller differs"):
                dist.preflight(self.selected[0], self.approval, root=self.root, api=self.fail)
            path.write_bytes(original)

    def test_previous_distribution_is_not_interchangeable(self):
        with patch.object(dist, "read_file", return_value=self.inputs):
            for target, entry in self.rows.items():
                with self.assertRaises(PacketError):
                    dist.signing_input(entry | {"product_version": self.previous})
                product = dist.signing_input(entry)
                product["component"] = dict(version=self.version, identifier=product["identifier"])
                with self.assertRaises(PacketError):
                    dist.check_product(product | {"install_location": f"/Library/Qleisli/{self.previous}"}, target, self.version)


class ReviewedInputs036(ReviewedInputs035):
    version = "0.3.6"
    label = "v036"
    previous = "0.3.5"


if __name__ == "__main__":
    unittest.main()
