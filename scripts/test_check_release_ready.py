#!/usr/bin/env python3
"""Synthetic readiness and adversarial CLI/provenance tests; no real release claim.

Hosted context, successful build receipts and release acceptance are simulated
in disposable repositories. Actual constitutional proof verification has its own
live tests; this suite neither fabricates human admission nor runs Lean builds.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from contextlib import redirect_stdout
import copy
import io
import json
import os
import re
from pathlib import Path
import subprocess
import sys
import tarfile
import tempfile
import textwrap
import unittest
from unittest.mock import patch

sys.dont_write_bytecode = True
import check_release_ready as checker
import ci_rust_artifacts as rust_artifacts
import ci_source_checks as source_checks
import test_ci_rust_artifacts as rust_test
from check_distribution import File
from check_ratification_packet import PacketError, ROOT

SCRIPT = ROOT / 'scripts/check_release_ready.py'
RESULT = dict(admitted_guarantees=2, pending_obligations=3, mode='source-identity-only')


def encoded(data):
    return (json.dumps(data, indent=2, sort_keys=True) + '\n').encode()


def next_approval(base, requirements):
    return dict(format="qleisli.stable-requirements-approval", version=1,
                product_version="0.3.1", requirements_base=base,
                requirements_sha256=checker.digest(requirements), decision="approved-before-release",
                approver="MGYamada", record="https://github.com/MGYamada/Qleisli/issues/703#issuecomment-1")


def next_owner_comment(approval):
    return dict(id=1, html_url=approval["record"],
                issue_url="https://api.github.com/repos/MGYamada/Qleisli/issues/703",
                user=dict(login="MGYamada", type="User"), author_association="OWNER",
                created_at="2026-12-01T08:00:00Z", updated_at="2026-12-01T08:00:00Z",
                body=f"Approve Qleisli v{approval['product_version']} release requirements `{approval['requirements_base']}` "
                     f"with SHA-256 `{approval['requirements_sha256']}`.")


def archive(files, prefix=''):
    stream = io.BytesIO()
    with tarfile.open(fileobj=stream, mode='w') as out:
        for name, data in files.items():
            if hasattr(data, 'data'):
                raw, mode = data.data, data.mode
            else:
                raw, mode = data, 0o644
            item = tarfile.TarInfo(prefix + name)
            item.size, item.mode = len(raw), mode
            out.addfile(item, io.BytesIO(raw))
    return stream.getvalue()


class MaintainerApproval(unittest.TestCase):
    def test_v031_approval_checks_github_author_identity_and_exact_statement(self):
        from stable_readiness import verify_next_approval

        approval = next_approval("a" * 40, b"reviewed requirements")
        comment = next_owner_comment(approval)
        verify_next_approval(approval, api=lambda _: encoded(comment))
        for changes in ({"updated_at": "2026-12-01T08:00:01Z"}, {"created_at": None},
                        {"updated_at": None}, {"created_at": "", "updated_at": ""}):
            with self.subTest(changes=changes), self.assertRaisesRegex(PacketError, "unedited"):
                verify_next_approval(approval, api=lambda _: encoded(dict(comment, **changes)))
        for changes in (
            {"id": True},
            {"html_url": approval["record"].replace("/703#", "/704#")},
            {"issue_url": "https://api.github.com/repos/MGYamada/Qleisli/issues/704"},
            {"user": {"login": "different-maintainer", "type": "User"}},
            {"user": {"login": "MGYamada", "type": "Bot"}},
            {"author_association": "MEMBER"},
        ):
            with self.subTest(changes=changes):
                with self.assertRaisesRegex(PacketError, "repository owner's comment"):
                    verify_next_approval(approval, api=lambda _: encoded(dict(comment, **changes)))
        for body in (
            comment["body"].replace("v0.3.1", "v0.3.0"),
            comment["body"].replace(approval["requirements_base"], "b" * 40),
            comment["body"].replace(approval["requirements_sha256"], "c" * 64),
            "> " + comment["body"],
        ):
            with self.subTest(body=body):
                with self.assertRaisesRegex(PacketError, "does not approve the exact"):
                    verify_next_approval(approval, api=lambda _: encoded(dict(comment, body=body)))
        with self.assertRaisesRegex(PacketError, "attributable maintainer decision"):
            verify_next_approval(dict(approval, record="https://example.com/approval"))


class MaintainedPair(unittest.TestCase):
    def test_release_requires_the_same_audited_candidate_and_companion(self):
        from release_site_readiness import verify_maintained_pair

        context = dict(commit="a" * 40, tree="b" * 40, attempt="2", run_id="9",
                       event="workflow_dispatch", repository="MGYamada/Qleisli")
        stdlib = dict(package_report_sha256="c" * 64, crate_sha256="d" * 64,
                      companion_commit="e" * 40, companion_version="0.3.1",
                      companion_lock_sha256="f" * 64, linked_lock_sha256="1" * 64,
                      kernel_sha256="7" * 64,
                      effective_std=dict(version="0.3.1", manifest_sha256="2" * 64))
        probes = dict(descriptor_limit=256,
                      grouped_import=dict(lint="unused_import", repair="passed",
                                          range=dict(path="main.qli", start=19, end=20, line=1, column=20),
                                          text="main.qli:1:20: warning[unused_import]: unused `z`"),
                      formatting=dict(sources=280, direct_updates=280,
                                      orchestrated_check_preserved_bytes=True, stale_identity_preserved_bytes=True,
                                      invalid_source_preserved_bytes=True),
                      build_reuse=dict(docs_siblings=280, inventory_files=284,
                                       artifact_path=f"target/qlirgo/{'3' * 64}/{'4' * 64}",
                                       reused_validated_artifact=True, rejected_extra_file=True))
        audit = dict(format="qleisli.maintained-source-audit", version=1, status="passed",
                     product_version="0.3.1", context=context, **stdlib,
                     candidate=dict(commit=context["commit"], tree=context["tree"], clean=True),
                     tools={"qlirgo": "4" * 64}, release_probes=probes)
        with tempfile.TemporaryDirectory() as temporary:
            evidence = Path(temporary)
            directory = evidence / f"maintained-qleisli-{context['commit']}-{context['attempt']}"
            directory.mkdir()
            path = directory / "maintained-qleisli.json"

            def receipt(value):
                raw = encoded(value)
                path.write_bytes(raw)
                return dict(result="success", outputs=dict(audit_sha256=checker.digest(raw)))

            job = receipt(audit)
            def verify(producer, reference=stdlib):
                verify_maintained_pair(evidence, producer, context, reference, checker.Snapshot(), "7" * 64)

            verify(job)
            with self.assertRaisesRegex(PacketError, "same-run Linux distribution checker"):
                verify(job, dict(stdlib, kernel_sha256="8" * 64))
            with self.assertRaisesRegex(PacketError, "missing checked same-run"):
                verify({"result": "skipped"})
            receipt(dict(audit, status="failed"))
            with self.assertRaisesRegex(PacketError, "trusted producer digest"):
                verify(job)
            for changes, diagnostic in (
                ({"version": True}, "unknown or failed"),
                ({"product_version": "0.3.0"}, "unknown or failed"),
                ({"context": dict(context, attempt="1")}, "different candidate or run"),
                ({"candidate": dict(audit["candidate"], tree="3" * 40)}, "different candidate or run"),
                ({"package_report_sha256": "3" * 64}, "different package_report_sha256"),
                ({"crate_sha256": "3" * 64}, "different crate_sha256"),
                ({"companion_commit": "3" * 40}, "different companion_commit"),
                ({"companion_version": "0.3.0"}, "different companion_version"),
                ({"companion_lock_sha256": "3" * 64}, "different companion_lock_sha256"),
                ({"linked_lock_sha256": "3" * 64}, "different linked_lock_sha256"),
                ({"kernel_sha256": "3" * 64}, "same-run Linux distribution checker"),
                ({"effective_std": dict(version="0.3.0")}, "different effective_std"),
                ({"release_probes": None}, "missing v0.3.1 companion release probes"),
                ({"release_probes": dict(probes, formatting=dict(probes["formatting"], direct_updates=279))},
                 "missing low-descriptor formatting"),
                ({"release_probes": dict(probes, build_reuse=dict(probes["build_reuse"], rejected_extra_file=False))},
                 "missing low-descriptor build reuse"),
                ({"release_probes": dict(probes, grouped_import=dict(probes["grouped_import"], text="whole declaration"))},
                 "missing exact grouped-import range"),
            ):
                with self.subTest(changes=changes), self.assertRaisesRegex(PacketError, diagnostic):
                    verify(receipt(dict(audit, **changes)))


class V031HostReceipts(unittest.TestCase):
    def test_matrix_cli_emits_the_approved_ci_routes(self):
        import qualify_v031_host as host

        approved = encoded(dict(host_routes=["linux-x86_64", "macos-arm64", "macos-x86_64"]))
        candidate = dict(commit="a" * 40, tree="b" * 40, clean=True)
        output = io.StringIO()
        with patch.object(sys, "argv", [host.__file__, "--matrix"]), \
                patch.object(host, "approved_next_requirements", return_value=approved), \
                patch.object(host, "clean_candidate", return_value=candidate), \
                patch.object(host, "reviewed_next_scope"), patch.object(host, "approved_next_companion"), \
                redirect_stdout(output):
            self.assertEqual(host.main(), 0)

        routes = json.loads(output.getvalue())["include"]
        self.assertEqual(
            [(row["route"], row["runner"], row["kernel"]) for row in routes],
            [("linux-x86_64", "ubuntu-24.04", "linux-gnu-archive"),
             ("macos-arm64", "macos-15", "source"),
             ("macos-x86_64", "macos-15-intel", "source")],
        )

    def test_requires_every_approved_route_and_the_exact_checked_pair(self):
        from check_v031_first_use import EXECUTION, PROJECT, SOURCE
        from qualify_v031_host import approved_routes, verify_host_receipts

        approved = encoded(dict(host_routes=["linux-x86_64"]))
        for names in ([], ["linux-x86_64", "linux-x86_64"], ["macos-unqualified"]):
            with self.subTest(names=names), self.assertRaisesRegex(PacketError, "approved v0.3.1 host routes"):
                approved_routes(encoded(dict(host_routes=names)))
        context = dict(commit="a" * 40, tree="b" * 40, attempt="2", run_id="9",
                       event="workflow_dispatch", repository="MGYamada/Qleisli")
        pair = dict(candidate=dict(commit=context["commit"], tree=context["tree"], clean=True),
                    crate_sha256="1" * 64, companion_commit="c" * 40, companion_lock_sha256="2" * 64,
                    linked_lock_sha256="3" * 64, tools=dict(qlirgo="4" * 64), kernel_sha256="5" * 64)
        stdlib = dict(pair, effective_std=dict(version="0.3.1", manifest_sha256="sha256:" + "6" * 64))
        observation = dict(executables_sha256={"qleisli": "7" * 64, "qlirgo": "4" * 64, "qleisli-kernel": "5" * 64},
                           effective_std=stdlib["effective_std"], native_requests=2,
                           sources={"Qlirgo.toml": checker.digest(PROJECT.encode()), "src/main.qli": checker.digest(SOURCE.encode())},
                           missing_checker=["qleisli", "qlirgo"], execution=EXECUTION)
        record = dict(format="qleisli.v031-host-first-use", version=1, product_version="0.3.1",
                      status="passed", context=context, route="linux-x86_64", gatekeeper="not-applicable",
                      pair=pair, first_use=observation)
        with tempfile.TemporaryDirectory() as temporary:
            evidence = Path(temporary)
            host = evidence / f"v031-companion-host-linux-x86_64-{context['commit']}-{context['attempt']}"
            host.mkdir()
            receipt = host / "first-use.json"
            receipt.write_bytes(encoded(record))

            def verify(*, job="success", routes=approved, kernel="5" * 64):
                return verify_host_receipts(evidence, dict(result=job), context, routes,
                                            stdlib, kernel, checker.Snapshot())

            self.assertEqual(verify(), {"linux-x86_64": checker.digest(encoded(record))})
            for kwargs, diagnostic in (
                (dict(job="skipped"), "missing successful same-run"),
                (dict(routes=encoded(dict(host_routes=["linux-x86_64", "macos-arm64"]))), "approved routes"),
                (dict(kernel="0" * 64), "different distribution checker"),
            ):
                with self.subTest(kwargs=kwargs), self.assertRaisesRegex(PacketError, diagnostic):
                    verify(**kwargs)
            for changes, diagnostic in (
                (dict(context=dict(context, attempt="1")), "wrong qualification context"),
                (dict(pair=dict(pair, companion_lock_sha256="0" * 64)), "wrong companion_lock_sha256"),
                (dict(first_use=dict(observation, native_requests=0)), "incomplete first-use"),
                (dict(first_use=dict(observation, missing_checker=["qleisli"])), "incomplete first-use"),
            ):
                with self.subTest(changes=changes):
                    receipt.write_bytes(encoded(dict(record, **changes)))
                    with self.assertRaisesRegex(PacketError, diagnostic):
                        verify()


class SyntheticRelease(unittest.TestCase):
    def test_candidate_cannot_be_its_own_reviewed_requirements_base(self):
        # This fixture already contains valid reviewed requirements and a
        # candidate acceptance record. Reject the identity collision first.
        with self.assertRaisesRegex(PacketError, "reviewed requirements base must differ from the candidate"):
            checker.check(self.root, base_ref=self.head, env=self.env, evidence=self.evidence)

    def test_stable_does_not_accept_a_beta_only_requirements_base(self):
        self.write('Cargo.toml', b'[package]\nname="qleisli"\nversion="0.3.0"\n')
        self.head = self.commit()
        self.env['GITHUB_SHA'] = self.head
        with self.assertRaisesRegex(checker.PacketError, 'stable release requires a supplement'):
            checker.check(self.root, base_ref=self.base, env=self.env, evidence=self.evidence)

    def v031_scope(self):
        ref = self.ref("release/evidence.txt")
        return dict(format="qleisli.v031-reviewed-scope", version=1,
                    mandatory_checks=["full-ci-and-msrv", "native-distribution", "candidate-companion",
                                      "companion-tool-regressions", "package-and-versioned-site"],
                    reviewed_issues=[dict(id=number, assessment="Synthetic scope observation.", evidence=[ref.copy()])
                                     for number in (339, 309, 353, 619, 620)],
                    deferred=[dict(id=number, target="0.3.2", reason="Synthetic deferral.", dependent_issues=[],
                                   decision="https://github.com/MGYamada/Qleisli/issues/703")
                              for number in (278, 497, 823, 824, 825)],
                    after_publication=["public-artifact-first-use", "registry-backed-companion"])

    def test_v031_scope_requires_exact_candidate_evidence_and_recorded_deferrals(self):
        from stable_readiness import reviewed_next_scope

        for change, diagnostic in (
            (lambda data: data["mandatory_checks"].remove("package-and-versioned-site"), "omitted a mandatory"),
            (lambda data: data["reviewed_issues"][0]["evidence"].clear(), "lacks reviewed evidence"),
            (lambda data: data["reviewed_issues"][0]["evidence"][0].update(sha256="0" * 64), "stale evidence"),
            (lambda data: data["deferred"].pop(), "lost a recorded deferral"),
            (lambda data: data["deferred"][0].update(dependent_issues=[284]), "dependent work"),
            (lambda data: data["after_publication"].clear(), "follow-up"),
        ):
            with self.subTest(diagnostic=diagnostic):
                scope = self.v031_scope()
                change(scope)
                with self.assertRaisesRegex(PacketError, diagnostic):
                    reviewed_next_scope(self.root, self.head, encoded(dict(scope=scope)), checker.Snapshot())

    def test_next_stable_requires_separately_approved_exact_requirements(self):
        import stable_readiness as stable

        requirements = encoded(dict(product_version="0.3.1", lineage="independent-review", scope=self.v031_scope()))
        self.write(stable.NEXT_REQUIREMENTS, requirements)
        base = self.commit()
        approval = next_approval(base, requirements)
        self.write(stable.NEXT_REQUIREMENTS_APPROVAL, encoded(approval))
        approved = self.commit()
        self.write(stable.NEXT_REQUIREMENTS, b"candidate replacement\n")
        self.write(stable.NEXT_REQUIREMENTS_APPROVAL, b"candidate replacement\n")
        self.write("Cargo.toml", b'[package]\nname="qleisli"\nversion="0.3.1"\n')
        self.head = self.commit()
        self.env["GITHUB_REF"] = "refs/heads/main"
        self.env["GITHUB_SHA"] = self.head
        main = dict(ref="refs/heads/main", object=dict(type="commit", sha=self.head))
        responses = {"repos/MGYamada/Qleisli/issues/comments/1": next_owner_comment(approval),
                     "repos/MGYamada/Qleisli/git/ref/heads/main": main}
        with patch("stable_readiness.github", side_effect=lambda path: encoded(responses[path])) as api:
            self.assertEqual(stable.approved_next_requirements(self.root, base, approved), requirements)
            api.assert_called_once_with("repos/MGYamada/Qleisli/issues/comments/1")
            with self.assertRaisesRegex(PacketError, "exact trusted approval commit"):
                checker.check(self.root, base_ref=base, env=self.env, evidence=self.evidence)
            for selected_base, selected_approval in ((self.head, approved), (base, self.head)):
                with self.subTest(candidate_as=(selected_base, selected_approval)):
                    with self.assertRaisesRegex(PacketError, "must differ from the candidate"):
                        checker.check(self.root, base_ref=selected_base,
                                      env=dict(self.env, RELEASE_APPROVAL_COMMIT=selected_approval))
            for event, wrong_ref, right_ref, diagnostic in (
                ("workflow_dispatch", "refs/heads/release/test", "refs/heads/main", "requires main"),
                ("push", "refs/tags/v0.3.0", "refs/tags/v0.3.1", "release tag and product version differ"),
            ):
                with self.subTest(event=event):
                    env = dict(self.env, GITHUB_EVENT_NAME=event, RELEASE_APPROVAL_COMMIT=approved)
                    with self.assertRaisesRegex(PacketError, diagnostic):
                        checker.check(self.root, base_ref=base, env=dict(env, GITHUB_REF=wrong_ref))
                    site_job = dict(result="success", outputs=dict(site_manifest_sha256="1" * 64))
                    maintained_job = dict(result="success", outputs=dict(audit_sha256="2" * 64))
                    host_job = dict(result="success")
                    host_receipts = {"macos-arm64": "8" * 64}
                    pre_tag = self.evidence / "v0.3.1-pre-tag-pair.json"
                    outputs = self.evidence / "step-output"
                    self.env.update(GITHUB_EVENT_NAME=event, GITHUB_REF=right_ref)
                    self.refresh_receipts(version="0.3.1", protocol="qleisli.native-result 4")
                    extra_jobs = {
                        "check-versioned-site": site_job, "check-qleisli": maintained_job,
                        "v031-companion-host": host_job,
                    }
                    env = dict(env, GITHUB_REF=right_ref, RELEASE_V031_PAIR_OUTPUT=str(pre_tag),
                               GITHUB_OUTPUT=str(outputs))
                    distribution = self.payloads["check-distribution"]
                    stdlib = dict(candidate=self.head, crate_sha256=checker.digest(distribution["package.crate"]),
                                  companion_commit="3" * 40, companion_lock_sha256="4" * 64,
                                  effective_std=dict(manifest_sha256="sha256:" + "5" * 64))
                    with patch.object(checker, "version_plan", return_value={}), \
                            patch("check_constitution.check_constitution", return_value=self.constitution_result()), \
                            patch("release_site_readiness.verify_site", return_value=stdlib) as site, \
                            patch("release_site_readiness.verify_maintained_pair") as maintained, \
                            patch("qualify_v031_host.verify_host_receipts", return_value=host_receipts) as hosts, \
                            patch("stable_readiness.previous_next_pair") as retained:
                        if event == "workflow_dispatch":
                            proof_files = self.payloads["check-lean"]
                            live = proof_files["constitution.json"]
                            source_only = json.loads(live)
                            source_only["result"]["mode"] = "source-identity-only"
                            proof_files["constitution.json"] = encoded(source_only)
                            self.refresh_job("check-lean")
                            with self.assertRaisesRegex(PacketError, "source-only or mismatched guarantee replay"):
                                checker.check(self.root, base_ref=base, evidence=self.evidence, env=dict(
                                    env, RELEASE_NEEDS_JSON=json.dumps(self.needs | extra_jobs)))
                            self.assertFalse(pre_tag.exists())
                            site.assert_not_called()
                            proof_files["constitution.json"] = live
                            self.refresh_job("check-lean")
                        env["RELEASE_NEEDS_JSON"] = json.dumps(self.needs | extra_jobs)
                        if event == "workflow_dispatch":
                            main["object"]["sha"] = base
                            with self.assertRaisesRegex(PacketError, "no longer the tip of main"):
                                checker.check(self.root, base_ref=base, env=env, evidence=self.evidence)
                            self.assertFalse(pre_tag.exists())
                            main["object"]["sha"] = self.head
                            site.reset_mock()
                            maintained.reset_mock()
                            hosts.reset_mock()
                        readiness = checker.check(self.root, base_ref=base, env=env, evidence=self.evidence)
                        self.assertEqual(readiness["status"], "ready-scoped-candidate")
                        self.assertEqual(readiness["publication"], "not-authorized-or-performed")
                        self.assertEqual(readiness["deferred_issues"], [278, 497, 823, 824, 825])
                        self.assertEqual(readiness["after_publication"], ["public-artifact-first-use",
                                                                         "registry-backed-companion"])
                        site.assert_called_once()
                        self.assertEqual(site.call_args.args[2:6], (site_job, checker.hosted_context(self.root, env),
                                                                    requirements, distribution))
                        maintained.assert_called_once()
                        self.assertEqual(maintained.call_args.args[1:4], (
                            maintained_job, checker.hosted_context(self.root, env), stdlib,
                        ))
                        self.assertEqual(maintained.call_args.args[5], checker.digest(b"SYNTHETIC NOT EXECUTABLE"))
                        hosts.assert_called_once()
                        self.assertEqual(hosts.call_args.args[1:5], (
                            host_job, checker.hosted_context(self.root, env), requirements, stdlib,
                        ))
                        if event == "workflow_dispatch":
                            retained.assert_not_called()
                            record = json.loads(pre_tag.read_bytes())
                            self.assertEqual(record, readiness["verified_pair"])
                            self.assertEqual(record["context"], checker.hosted_context(self.root, env))
                            self.assertEqual(record["approval_commit"], approved)
                            self.assertEqual(record["requirements_sha256"], checker.digest(requirements))
                            self.assertEqual(record["artifacts_sha256"]["site_manifest"], "1" * 64)
                            self.assertEqual(record["artifacts_sha256"]["host_receipts"],
                                             checker.digest(json.dumps(host_receipts, sort_keys=True).encode()))
                            self.assertEqual(record["artifacts_sha256"]["distribution"],
                                             checker.digest(distribution["distribution.json"]))
                            for key in ("apple_silicon_checker", "linux_checker"):
                                self.assertEqual(record["artifacts_sha256"][key],
                                                 checker.digest(b"SYNTHETIC NOT EXECUTABLE"))
                            self.assertEqual(outputs.read_text(), "v031_pair_record=true\n")
                            pre_tag.unlink()
                        else:
                            self.assertFalse(pre_tag.exists())
                            retained.assert_called_once()
                            actual = retained.call_args.args[2]
                            self.assertEqual(actual["context"], checker.hosted_context(self.root, env))
                            self.assertEqual(actual["companion_commit"], stdlib["companion_commit"])

        for change in (
            {"product_version": "0.3.0"},
            {"decision": "approved-post-release"},
            {"requirements_base": self.base},
            {"requirements_sha256": "0" * 64},
        ):
            with self.subTest(change=change):
                self.write(stable.NEXT_REQUIREMENTS_APPROVAL, encoded(dict(approval, **change)))
                mismatched = self.commit()
                self.write("candidate.txt", mismatched.encode())
                self.commit()
                with self.assertRaisesRegex(PacketError, "does not bind the exact requirements"):
                    stable.approved_next_requirements(self.root, base, mismatched)
        with self.assertRaisesRegex(PacketError, "separate requirements approval commit"):
            stable.approved_next_requirements(self.root, base, base)

    def test_next_stable_requirements_enforce_reviewed_lineage(self):
        import stable_readiness as stable

        for lineage, refusal in (
            ("strict-ancestor", "requires the adopted independent-review lineage"),
            ("independent-review", None),
            ("pending", "requires the adopted independent-review lineage"),
        ):
            with self.subTest(lineage=lineage):
                requirements = encoded(dict(product_version="0.3.1", lineage=lineage))
                self.write(stable.NEXT_REQUIREMENTS, requirements)
                head = self.commit()
                base = self.git("commit-tree", f"{head}^{{tree}}", "-m", "Separate review").decode().strip()
                approval = next_approval(base, requirements)
                self.write(stable.NEXT_REQUIREMENTS_APPROVAL, encoded(approval))
                approved = self.commit()
                self.write("candidate.txt", lineage.encode())
                self.commit()
                with patch("stable_readiness.github", return_value=encoded(next_owner_comment(approval))) as api:
                    if refusal:
                        with self.assertRaisesRegex(PacketError, refusal):
                            stable.approved_next_requirements(self.root, base, approved)
                        api.assert_not_called()
                    else:
                        self.assertEqual(stable.approved_next_requirements(self.root, base, approved), requirements)

    def test_v032_approval_binds_the_exact_candidate_and_review(self):
        import check_v032_requirements as v032

        self.write("Cargo.toml", b'[package]\nname="qleisli"\nversion="0.3.2"\n')
        candidate = self.commit()
        scope = dict(format="qleisli.v032-release-requirements", version=1, product_version="0.3.2",
                     candidate=candidate, lineage="independent-review", scope={"test-only": True})

        def review(criteria, **changes):
            raw = encoded(criteria)
            self.write(v032.REQUIREMENTS, raw)
            base = self.commit()
            approval = dict(next_approval(base, raw), product_version="0.3.2")
            approval.update(changes)
            self.write(v032.APPROVAL, encoded(approval))
            decision = self.commit()
            self.git("checkout", "--quiet", "--detach", candidate)
            return base, decision, next_owner_comment(approval)

        base, decision, comment = review(scope)
        self.write(v032.REQUIREMENTS, b"local unreviewed criteria\n")
        result = v032.check(self.root, base, decision, api=lambda _: encoded(comment))
        self.assertEqual(result["status"], "requirements-approved")
        self.assertEqual(result["candidate"], candidate)
        self.assertEqual(result["requirements_sha256"], checker.digest(encoded(scope)))

        for trusted_base, approval in ((candidate, decision), (base, candidate), (base, base), ("main", decision)):
            with self.subTest(base=trusted_base, approval=approval), self.assertRaises(PacketError):
                v032.check(self.root, trusted_base, approval, api=lambda _: encoded(comment))
        for changed in (dict(comment, author_association="MEMBER"),
                        dict(comment, body=comment["body"].replace("v0.3.2", "v0.3.1"))):
            with self.subTest(comment=changed), self.assertRaises(PacketError):
                v032.check(self.root, base, decision, api=lambda _: encoded(changed))
        (self.root / v032.REQUIREMENTS).unlink()
        self.git("checkout", "--quiet", "--detach", decision)
        self.assertEqual(v032.check(self.root, base, decision, api=lambda _: encoded(comment),
                                    candidate=candidate), result)
        with self.assertRaisesRegex(PacketError, "different candidate"):
            v032.check(self.root, base, decision, api=lambda _: encoded(comment), candidate=self.base)
        self.git("checkout", "--quiet", "--detach", candidate)

        for criteria, changes, diagnostic in (
            (dict(scope, candidate=self.base), {}, "different candidate"),
            (dict(scope, scope={}), {}, "lack a reviewed scope"),
            (scope, {"requirements_sha256": "0" * 64}, "does not bind the exact"),
        ):
            with self.subTest(diagnostic=diagnostic):
                base, decision, comment = review(criteria, **changes)
                with self.assertRaisesRegex(PacketError, diagnostic):
                    v032.check(self.root, base, decision, api=lambda _: encoded(comment))

    def test_v033_approval_binds_the_candidate_tree_and_all_companion_locks(self):
        import check_v033_requirements as v033
        self.verify_pair_approval(v033, "0.3.3", "v033")

    def test_v034_approval_binds_the_candidate_tree_and_all_companion_locks(self):
        import check_v034_requirements as v034
        self.verify_pair_approval(v034, "0.3.4", "v034")

    def test_v035_approval_binds_the_candidate_tree_and_all_companion_locks(self):
        import check_v035_requirements as v035
        self.verify_pair_approval(v035, "0.3.5", "v035")

    def test_v036_approval_binds_the_candidate_tree_and_all_companion_locks(self):
        import check_v036_requirements as v036
        import paired_requirements

        self.verify_pair_approval(v036, "0.3.6", "v036")
        for version in ("0.3.2", "0.3.5-rc", "0.3.6-rc", "0.3.7"):
            with self.subTest(version=version), self.assertRaisesRegex(PacketError, "unsupported paired"):
                paired_requirements.check(self.root, self.base, self.base, version=version)

    def verify_pair_approval(self, profile, version, label):
        from check_qlirgo_support import WORKSPACES

        self.write("Cargo.toml", f'[package]\nname="qleisli"\nversion="{version}"\npublish=false\n'.encode())
        pins = dict(version=version, commit="e" * 40, linter="qlilint",
                    locks={name: checker.digest(name.encode()) for name in WORKSPACES})
        config = (f'format = 1\n[support-pair."{version}"]\nversion = "{version}"\nlinter = "qlilint"\n'
                  f'commit = "{pins["commit"]}"\n[support-pair."{version}".locks]\n')
        config += "".join(f'"{name}" = "{sha}"\n' for name, sha in pins["locks"].items())
        self.write(profile.PIN, config.encode())
        candidate = self.commit()
        tree = self.git("rev-parse", "HEAD^{tree}").decode().strip()
        document = b"Reviewed release stages and issue dispositions\n"
        scope = dict(source_tree=tree, support_pair=pins,
                     review=dict(path=profile.REVIEW, sha256=checker.digest(document)))

        def review(selected):
            self.write(profile.REVIEW, document)
            raw = encoded(dict(format=f"qleisli.{label}-release-requirements", version=1, product_version=version,
                               candidate=candidate, lineage="independent-review", scope=selected))
            self.write(profile.REQUIREMENTS, raw)
            base = self.commit()
            approval = dict(next_approval(base, raw), product_version=version,
                            record="https://github.com/MGYamada/Qleisli/issues/858#issuecomment-1")
            self.write(profile.APPROVAL, encoded(approval))
            decision = self.commit()
            self.git("checkout", "--quiet", "--detach", candidate)
            comment = next_owner_comment(approval)
            comment["issue_url"] = "https://api.github.com/repos/MGYamada/Qleisli/issues/858"
            return base, decision, comment

        base, decision, comment = review(scope)
        result = profile.check(self.root, base, decision, api=lambda _: encoded(comment))
        self.assertEqual(result["format"], f"qleisli.{label}-requirements-approval-receipt")
        self.assertEqual(result["product_version"], version)
        self.assertEqual(result["status"], "requirements-approved")
        self.assertEqual(result["candidate"], candidate)
        self.assertEqual(result["source_tree"], tree)
        self.assertEqual(result["support_pair"], pins)
        self.assertEqual(result["review_sha256"], checker.digest(document))
        with self.assertRaisesRegex(PacketError, "requires an exact trusted approval commit"):
            profile.check(self.root, base, None)
        with self.assertRaisesRegex(PacketError, "separate requirements approval commit"):
            profile.check(self.root, base, base)
        with self.assertRaisesRegex(PacketError, "not the repository owner's comment"):
            profile.check(self.root, base, decision, api=lambda _: encoded(dict(comment, author_association="MEMBER")))
        self.git("checkout", "--quiet", "--detach", decision)
        self.assertEqual(profile.check(self.root, base, decision, api=lambda _: encoded(comment),
                                       candidate=candidate), result)
        self.git("checkout", "--quiet", "--detach", candidate)
        with self.assertRaisesRegex(PacketError, "does not approve"):
            other = dict(comment, body=comment["body"].replace(f"v{version}", "v0.3.2"))
            profile.check(self.root, base, decision, api=lambda _: encoded(other))
        with self.assertRaisesRegex(PacketError, "different candidate"):
            profile.check(self.root, base, decision, api=lambda _: encoded(comment), candidate=self.base)

        alternatives = [dict(scope, source_tree="f" * 40),
                        dict(source_tree=tree, support_pair=pins),
                        dict(scope, review=dict(scope["review"], sha256="a" * 64)),
                        dict(scope, review=dict(scope["review"], path="release/v0.3.2-requirements-review.md")),
                        dict(scope, support_pair=dict(pins, commit="c" * 40))]
        for workspace in WORKSPACES:
            locks = pins["locks"] | {workspace: "0" * 64}
            alternatives.append(dict(scope, support_pair=dict(pins, locks=locks)))
        for altered in alternatives:
            base, decision, comment = review(altered)
            with self.subTest(scope=altered), self.assertRaisesRegex(PacketError, "unreviewed"):
                profile.check(self.root, base, decision, api=lambda _: encoded(comment))

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix='qleisli-release-test-')
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name).resolve() / 'candidate'
        self.root.mkdir()
        self.evidence = Path(self.temp.name) / 'evidence'
        self.evidence.mkdir()
        self.git('init', '--quiet')
        self.write('Cargo.toml', b'[package]\nname="qleisli"\nversion="0.3.0-alpha"\n')
        self.write('lean/schema-registry.json', b'{}\n')
        for name in sorted(checker.NATIVE_BUILD_SUPPORT | {'scripts/archive_lean_kernel.py'}):
            self.write(name, b'# Synthetic source identity only\n')
        self.write('lean-kernel/Main.lean', b'-- Synthetic artifact input; not a proof\n')
        self.write('release/issue-snapshot.txt', b'Synthetic criterion for test only.\n')
        self.write('release/review.txt', b'Synthetic review; not human authority or an Issue decision.\n')
        self.write('release/evidence.txt', b'Synthetic positive/negative/implementation reference.\n')
        rust_test.prepare_root(self.root)
        # Match the actual ledger's distinct binding/pending identity fields.
        # The prior {'id': ...} pending fixture concealed a production KeyError.
        interpretations = ['PR-2026-01', 'QS-2026-01', 'RS-2026-01']
        self.ledger = dict(
            binding_interpretations=[dict(id=name, jurisdiction=name[:2]) for name in interpretations],
            discharged_guarantees=[{'id': name} for name in ['QS-QLV1-OWNERSHIP-2026-01', 'QS-QLV1-SCOPE-2026-01']],
            pending_obligations=[dict(interpretation=name, formalization_status='pending-coverage-and-adequacy-review',
                                     proof_status='not-discharged', evidence_bindings=[]) for name in interpretations])
        self.write(checker.LEDGER, encoded(self.ledger))
        self.requirements = dict(format='qleisli.release-requirements', version=1, release_line='0.3.0',
                                identities=checker.IDENTITIES, groups=checker.GROUPS,
                                review=self.ref('release/review.txt'), issues=[
            dict(id=number, snapshot=self.ref('release/issue-snapshot.txt'), criteria=[dict(
                id='C1', text='Synthetic criterion for test only.', scope='required', roles=sorted(checker.ROLES))])
            for number in sorted(checker.ISSUES)])
        for row in self.requirements['issues']:
            if row['id'] in {39, 63}:
                row['criteria'][0].update(scope='explicit-later-version', roles=[])
        self.write(checker.REQUIREMENTS, encoded(self.requirements))
        self.base = self.commit()
        self.acceptance = dict(format='qleisli.release-acceptance', version=1,
            requirements_sha256=checker.digest(encoded(self.requirements)), identities=checker.IDENTITIES,
            schema_registry=self.ref('lean/schema-registry.json'),
            proof_scope=dict(claim='scoped-pre-v1', ledger_sha256=self.ref(checker.LEDGER)['sha256'],
                             admitted=sorted(row['id'] for row in self.ledger['discharged_guarantees']),
                             pending=sorted(row['interpretation'] for row in self.ledger['pending_obligations'])),
            issues=[dict(id=number, criteria=[dict(id='C1', disposition='implemented', review=self.ref('release/review.txt'),
                        evidence={role: self.ref('release/evidence.txt') for role in checker.ROLES})]) for number in sorted(checker.ISSUES)])
        for row in self.acceptance['issues']:
            if row['id'] in {39, 63}:
                row['criteria'][0].update(disposition='explicit-later-version', evidence={})
        self.write(checker.ACCEPTANCE, encoded(self.acceptance))
        self.head = self.commit()
        self.env = dict(GITHUB_ACTIONS='true', GITHUB_REPOSITORY='MGYamada/Qleisli', GITHUB_EVENT_NAME='workflow_dispatch',
                        GITHUB_REF='refs/heads/release/test', GITHUB_RUN_ID='17', GITHUB_RUN_ATTEMPT='2',
                        GITHUB_SHA=self.head, RELEASE_READINESS='true')
        self.refresh_receipts()

    def git(self, *args):
        return subprocess.check_output(['git', '-C', str(self.root), '-c', 'user.name=Synthetic Test',
            '-c', 'user.email=synthetic@example.invalid', '-c', 'commit.gpgsign=false', '-c', 'core.hooksPath=/dev/null',
            '-c', 'maintenance.auto=false', '-c', 'gc.auto=0', *args], stderr=subprocess.PIPE)

    def commit(self):
        self.git('add', '--all'); self.git('commit', '--quiet', '-m', 'Synthetic verification fixture')
        return self.git('rev-parse', 'HEAD').decode().strip()

    def write(self, name, data):
        path = self.root / name; path.parent.mkdir(parents=True, exist_ok=True); path.write_bytes(data)

    def ref(self, name):
        return dict(path=name, sha256=checker.digest((self.root / name).read_bytes()))

    def directory(self, job):
        return self.evidence / f'release-receipt-{job}-{self.head}-2'

    def test_select_v031_linux_checker_from_the_exact_attempt(self):
        self.write("Cargo.toml", b'[package]\nname="qleisli"\nversion="0.3.1"\n')
        self.head = self.commit()
        self.refresh_receipts(version="0.3.1", protocol=checker.V031_IDENTITIES["native_protocol"])
        receipt = self.needs["check-lean-kernel"]["outputs"]["release_receipt_sha256"]
        output = self.evidence / "selected"
        env = dict(self.env, RELEASE_KERNEL_RECEIPT_SHA256=receipt)
        with self.assertRaisesRegex(PacketError, "differs from trusted producer digest"):
            checker.select_release_linux_checker(self.root, self.evidence, output,
                                                 dict(env, RELEASE_KERNEL_RECEIPT_SHA256="0" * 64))
        self.assertFalse(output.exists())
        checker.select_release_linux_checker(self.root, self.evidence, output, env)
        self.assertEqual(output.read_bytes(), b"SYNTHETIC NOT EXECUTABLE")
        self.assertEqual(output.stat().st_mode & 0o777, 0o755)

    def refresh_receipts(self, *, version="0.3.0-alpha", protocol=checker.IDENTITIES["native_protocol"]):
        self.env['GITHUB_SHA'] = self.head
        self.context = checker.hosted_context(self.root, self.env)
        self.needs = {'changes': dict(result='success', outputs=dict(profile='full', proof_lane='full', head=self.head))}
        self.payloads = {job: {} for job in checker.SUITES}
        self.rust_inputs = {}
        tracked = checker.tracked_files(self.root, self.head)
        source = archive(tracked)
        data = rust_test.SyntheticRustReceipts(self.root, self.context, source_checks.snapshot(self.root),
                                               checker.digest(source))
        for profile, job in [('latest', 'check-rust'), ('msrv', 'check-rust-msrv')]:
            children = {part: rust_artifacts.encoded(data.child(profile, part)) for part in ('differential', 'remaining')}
            pair = rust_artifacts.aggregate_files(self.root, self.context, profile, children,
                                                 binding=source_checks.snapshot(self.root))
            self.rust_inputs[job] = pair
            self.payloads[job] = {'rust-' + name: raw for name, raw in pair.items()}
        proof = dict(format='qleisli.release-constitution', version=1, context=self.context,
                     ledger_sha256=self.ref(checker.LEDGER)['sha256'], result=dict(self.constitution_result(), mode='current-Lean-replay'))
        self.payloads['check-lean']['constitution.json'] = encoded(proof)
        crate = archive({'Cargo.toml': (self.root/'Cargo.toml').read_bytes(),
                         '.cargo_vcs_info.json': encoded({'git': {'sha1': self.head}})}, f'qleisli-{version}/')
        report = dict(format='qleisli.distribution-validation', version=2, status='passed',
                      archive_rust=rust_artifacts.archive_evidence(self.rust_inputs['check-rust']),
                      candidate=dict(commit=self.head, tree=self.context['tree'], clean=True), package=dict(version=version),
                      installed_quickstart=dict(package='qleisli', version=version, checks=['Bell check/run/sample in text and JSON', 'embedded qft2', 'reject measured-owner reuse']),
                      commands=[dict(exit_code=0)], crate=dict(sha256=checker.digest(crate)), source_archive=dict(sha256=checker.digest(source)))
        self.payloads['check-distribution'] = {'distribution.json': encoded(report), 'package.crate': crate, 'source.tar': source}
        for job, target in checker.NATIVE_JOBS.items():
            sources = {name: checker.digest(file.data) for name, file in tracked.items()
                       if name.startswith('lean-kernel/') or name in checker.NATIVE_BUILD_SUPPORT}
            payload = {'bin/qleisli-kernel': b'SYNTHETIC NOT EXECUTABLE', 'LICENSE': b'Apache-2.0', 'NOTICE': b'fixture', 'lean-runtime-licenses/LICENSE': b'fixture'}
            manifest = dict(format='qleisli.native-bundle', version=1, package_version=version, protocol=protocol,
                            validation=dict(lane='full', fresh_replay=True), sources=sources, files={name: checker.digest(raw) for name, raw in payload.items()})
            payload['manifest.json'] = encoded(manifest)
            payload['distribution.json'] = encoded(dict(format='qleisli.kernel-distribution', version=1, source_commit=self.head,
                package_version=version, target=target, bundle_manifest_sha256=checker.digest(payload['manifest.json']),
                archive_script_sha256=self.ref('scripts/archive_lean_kernel.py')['sha256']))
            name = f'qleisli-kernel-{version}-{target}.tar.gz'
            payload['bin/qleisli-kernel'] = File(payload['bin/qleisli-kernel'], 0o755)
            raw = archive(payload, name[:-7] + '/')
            self.payloads[job] = {name: raw, name+'.sha256': f'{checker.digest(raw)}  {name}\n'.encode()}
        for job in checker.SUITES:
            self.refresh_job(job)

    def refresh_job(self, job, **updates):
        directory = self.directory(job); directory.mkdir(parents=True, exist_ok=True)
        for name, raw in self.payloads[job].items(): (directory/name).write_bytes(raw)
        receipt = dict(format='qleisli.release-job', version=1, context=self.context, job=job,
                       files={name: checker.digest(raw) for name, raw in self.payloads[job].items()})
        receipt.update(updates)
        raw = encoded(receipt); (directory/'receipt.json').write_bytes(raw)
        self.needs[job] = dict(result='success', outputs=dict(release_receipt_sha256=checker.digest(raw)))
        self.env['RELEASE_NEEDS_JSON'] = json.dumps(self.needs)

    def constitution_result(self):
        result = dict(RESULT, ledger_sha256=self.ref(checker.LEDGER)['sha256'])
        if 'supplemental_interpretations' in self.ledger:
            result['supplemental_pending_obligations'] = len(self.ledger['supplemental_interpretations'])
        return result

    def check(self):
        # Only the already separately tested expensive/version/constitutional
        # services are simulated. Artifact, Git, coverage, provenance and CLI
        # helpers remain production code. No synthetic record enters real ledger.
        with patch.object(checker, 'version_plan', return_value={}), patch('check_constitution.check_constitution', return_value=self.constitution_result()) as constitutional:
            result = checker.check(self.root, base_ref=self.base, env=self.env, evidence=self.evidence)
            constitutional.assert_called_once_with(self.root, base_ref=self.base)
            return result

    def reject(self, phrase):
        with self.assertRaisesRegex((PacketError, ValueError), phrase): self.check()

    def update_acceptance(self, mutate):
        mutate(self.acceptance); self.write(checker.ACCEPTANCE, encoded(self.acceptance)); self.head=self.commit(); self.refresh_receipts()

    def test_complete_synthetic_candidate_retains_pending_scope(self):
        result=self.check()
        self.assertEqual((result['admitted'], result['pending']), (2,3))
        self.assertEqual(result['publication'], 'not-authorized-or-performed')

    def use_approved_alpha_scope(self):
        # Copy the actual approved packet into the disposable repo; no synthetic
        # human act is admitted. The proof/build services remain mocked above.
        for path in checker.ALPHA_RECORDS:
            self.write(path, (ROOT / path).read_bytes())
        (self.root / checker.REQUIREMENTS).unlink()
        self.base = self.commit()
        self.alpha_acceptance = dict(
            format='qleisli.alpha-release-acceptance', version=1,
            product_version='0.3.0-alpha',
            requirements_sha256=self.ref('release/alpha-scope-approval.json')['sha256'],
            identities=checker.IDENTITIES, schema_registry=self.ref('lean/schema-registry.json'),
            proof_scope=copy.deepcopy(self.acceptance['proof_scope']))
        self.write(checker.ALPHA_ACCEPTANCE, encoded(self.alpha_acceptance))
        self.head = self.commit()
        self.refresh_receipts()

    def test_approved_alpha_snapshot_retains_pending_obligations_and_all_receipts(self):
        self.add_exactness_supplement()
        self.use_approved_alpha_scope()
        result = self.check()
        self.assertEqual(result['release_scope'], 'alpha-development-snapshot')
        self.assertEqual((result['admitted'], result['pending']), (2, 4))
        self.assertEqual(result['publication'], 'not-authorized-or-performed')

    def test_alpha_approval_does_not_authorize_any_other_release_version(self):
        self.use_approved_alpha_scope()
        for version in ['0.3.0', '0.3.0-alpha.1', '0.3.0-beta', '0.3.0-rc']:
            with self.subTest(version=version), self.assertRaisesRegex(PacketError, 'missing reviewed'):
                checker.requirements(self.root, self.base, checker.Snapshot(), product_version=version)

    def test_alpha_packet_must_match_both_reviewed_base_and_approved_bytes(self):
        self.use_approved_alpha_scope()
        for path in checker.ALPHA_RECORDS:
            with self.subTest(path=path):
                original = (self.root / path).read_bytes()
                self.write(path, original + b'\n')
                with self.assertRaisesRegex(PacketError, 'differs from the trusted base'):
                    checker.requirements(self.root, self.base, checker.Snapshot(), product_version='0.3.0-alpha')
                bad_base = self.commit()
                with self.assertRaisesRegex(PacketError, 'exact reviewed approval'):
                    checker.requirements(self.root, bad_base, checker.Snapshot(), product_version='0.3.0-alpha')
                self.write(path, original)

    def test_alpha_scope_cannot_hide_a_missing_producer_or_stale_attempt(self):
        self.use_approved_alpha_scope()
        original = self.needs.copy()
        del self.needs['check-rust-msrv']
        self.env['RELEASE_NEEDS_JSON'] = json.dumps(self.needs)
        self.reject('missing|unexpected')
        self.needs = original
        self.refresh_job('check-rust-msrv', context={**self.context, 'attempt': '1'})
        self.reject('context|attempt|stale')

    def test_alpha_scope_cannot_hide_pending_proofs_or_invent_conformance(self):
        self.use_approved_alpha_scope()
        for field, value in [('claim', 'full-conformance'), ('pending', [])]:
            with self.subTest(field=field):
                modified = copy.deepcopy(self.alpha_acceptance)
                modified['proof_scope'][field] = value
                self.write(checker.ALPHA_ACCEPTANCE, encoded(modified))
                self.head = self.commit()
                self.refresh_receipts()
                self.reject('full constitutional|proof scope pending')

    def add_exactness_supplement(self):
        # Synthetic references intentionally point to labelled synthetic review
        # bytes. The constitutional service is mocked here, never human authority.
        self.ledger['supplemental_interpretations'] = [dict(
            id='EXACT-2026-01', jurisdictions=['QS', 'PR', 'RS'],
            applies_to=['QS-2026-01', 'PR-2026-01', 'RS-2026-01'],
            adoption=self.ref('release/review.txt'), reviewed_text=self.ref('release/review.txt'),
            formalization_status='pending-coverage-and-adequacy-review',
            proof_status='not-discharged', evidence_bindings=[])]
        self.write(checker.LEDGER, encoded(self.ledger))
        self.update_acceptance(lambda x: x['proof_scope'].update(
            ledger_sha256=self.ref(checker.LEDGER)['sha256'],
            pending=['EXACT-2026-01', 'PR-2026-01', 'QS-2026-01', 'RS-2026-01']))

    def test_live_ledger_row_shapes_disclose_three_obligations_and_exactness(self):
        # Read actual production rows independently of the synthetic fixture.
        # This would fail with KeyError('id') under the old pending extraction.
        ledger = json.loads((ROOT / checker.LEDGER).read_bytes())
        disclosure = checker.proof_disclosures(ledger)
        self.assertEqual(disclosure['pending'],
                         ['EXACT-2026-01', 'PR-2026-01', 'QS-2026-01', 'RS-2026-01'])
        self.assertEqual(disclosure['admitted'],
                         ['QS-QLV1-OWNERSHIP-2026-01', 'QS-QLV1-SCOPE-2026-01'])
        self.assertEqual({row['jurisdiction'] for row in ledger['binding_interpretations']},
                         {'QS', 'PR', 'RS'})

    def test_complete_synthetic_supplement_remains_pending_and_in_live_receipt(self):
        self.add_exactness_supplement()
        result = self.check()
        self.assertEqual((result['admitted'], result['pending']), (2, 4))
        self.assertEqual(result['publication'], 'not-authorized-or-performed')
        proof = json.loads(self.payloads['check-lean']['constitution.json'])
        self.assertEqual(proof['result']['pending_obligations'], 3)
        self.assertEqual(proof['result']['supplemental_pending_obligations'], 1)
        # A pre-supplement success receipt cannot stand for the active ledger,
        # even with updated ledger digest and trusted producer digest.
        del proof['result']['supplemental_pending_obligations']
        self.payloads['check-lean']['constitution.json'] = encoded(proof)
        self.refresh_job('check-lean')
        self.reject('mismatched guarantee replay')

    def test_hidden_supplement_and_fabricated_supplement_discharge_reject(self):
        self.add_exactness_supplement()
        original = copy.deepcopy(self.acceptance)
        changes = [
            lambda scope: scope['pending'].remove('EXACT-2026-01'),
            lambda scope: scope['admitted'].append('EXACT-2026-01'),
            lambda scope: scope['pending'].append('EXACT-2026-01'),
        ]
        for change in changes:
            with self.subTest(change=change):
                self.acceptance = copy.deepcopy(original)
                self.update_acceptance(lambda x: change(x['proof_scope']))
                self.reject('proof scope')

    def test_pending_identity_scope_and_status_must_bind_actual_ledger_rows(self):
        self.add_exactness_supplement()
        changes = [
            lambda x: x['pending_obligations'][0].update(id='PR-2026-01'),
            lambda x: x['pending_obligations'][0].update(interpretation='unadopted'),
            lambda x: x['pending_obligations'].append(x['pending_obligations'][0]),
            lambda x: x['pending_obligations'][0].update(proof_status='discharged'),
            lambda x: x['supplemental_interpretations'].append(x['supplemental_interpretations'][0]),
            lambda x: x['supplemental_interpretations'][0].update(id='QS-2026-01'),
            lambda x: x['supplemental_interpretations'][0].update(applies_to=['unadopted']),
            lambda x: x['supplemental_interpretations'][0].update(jurisdictions=['EXACT']),
            lambda x: x['supplemental_interpretations'][0].update(proof_status='discharged'),
            lambda x: x['supplemental_interpretations'][0].update(evidence_bindings=[{'proof': 'invented'}]),
        ]
        for change in changes:
            with self.subTest(change=change):
                ledger = copy.deepcopy(self.ledger)
                change(ledger)
                with self.assertRaises(PacketError):
                    checker.proof_disclosures(ledger)

    def test_missing_duplicate_issue_and_removed_criterion_reject(self):
        original=copy.deepcopy(self.acceptance)
        for change in [lambda x:x['issues'].pop(), lambda x:x['issues'].append(x['issues'][0]), lambda x:x['issues'][0]['criteria'].clear()]:
            with self.subTest(change=change):
                self.acceptance=copy.deepcopy(original); self.update_acceptance(change); self.reject('ID')

    def test_prior_108_issue_candidate_cannot_omit_exactness_requirement_or_acceptance(self):
        self.assertIn(311, checker.GROUPS['G02'])
        self.omitted_issue_packet_rejects(self.beta_additions() | {311, 315, 317}, 108)

    def test_prior_109_issue_candidate_cannot_omit_body_derived_effect_work(self):
        self.assertIn(315, checker.GROUPS['G10'])
        self.omitted_issue_packet_rejects(self.beta_additions() | {315, 317}, 109)

    def test_prior_110_issue_candidate_cannot_omit_semantic_stdlib_work(self):
        self.assertIn(317, checker.GROUPS['G10'])
        self.omitted_issue_packet_rejects(self.beta_additions() | {317}, 110)

    @staticmethod
    def beta_additions():
        # Independent, user-selected 2026-10-12 scope; do not derive this oracle
        # from the production constant whose omissions it must detect.
        return {14, 38, 78, 342, 343, 350, 352, 355,
                362, 363, 364, 365, 366, 367, 368, 369}

    def test_beta_inventory_preserves_all_111_and_adds_exactly_sixteen(self):
        historical = {n for group in checker.HISTORICAL_GROUPS.values() for n in group}
        self.assertEqual(len(historical), 111)
        self.assertEqual(len(checker.ISSUES), 127)
        self.assertEqual(sum(map(len, checker.GROUPS.values())), 127)
        self.assertEqual(checker.ISSUES, historical | self.beta_additions())
        self.assertFalse(historical & self.beta_additions())
        self.omitted_issue_packet_rejects(self.beta_additions(), 111)

    def test_resumed_issues_cannot_use_a_historical_deferral_even_at_reviewed_base(self):
        original = copy.deepcopy(self.requirements)
        for number in [83]:
            with self.subTest(issue=number):
                self.requirements = copy.deepcopy(original)
                row = next(row for row in self.requirements['issues'] if row['id'] == number)
                row['criteria'][0].update(scope='explicit-later-version', roles=[])
                self.write(checker.REQUIREMENTS, encoded(self.requirements))
                self.base = self.commit()
                with self.assertRaisesRegex(PacketError, f'Issue {number}: resumed for beta'):
                    checker.requirements(self.root, self.base, checker.Snapshot(),
                                         product_version='0.3.0-beta')

    def test_reviewed_39_and_63_exclusions_are_retained_without_implementation_credit(self):
        snapshot = checker.Snapshot()
        expected, raw = checker.requirements(self.root, self.base, snapshot,
                                              product_version='0.3.0-beta')
        self.assertEqual(len(expected['issues']), 127)
        required = {row['id'] for row in expected['issues']
                    if row['criteria'][0]['scope'] == 'required'}
        self.assertEqual(required, checker.ISSUES - {39, 63})
        self.assertEqual(len(required), 125)
        checker.acceptance(self.root, expected, raw, snapshot, self.ledger)
        for number in [39, 63]:
            with self.subTest(issue=number):
                record = next(row for row in self.acceptance['issues'] if row['id'] == number)['criteria'][0]
                record['disposition'] = 'implemented'
                self.write(checker.ACCEPTANCE, encoded(self.acceptance))
                with self.assertRaisesRegex(PacketError, 'unresolved or unauthorized exclusion'):
                    checker.acceptance(self.root, expected, raw, checker.Snapshot(), self.ledger)
                record['disposition'] = 'explicit-later-version'

    def test_reviewed_base_cannot_classify_approved_exclusion_as_required(self):
        for number in [39, 63]:
            with self.subTest(issue=number):
                requirements = copy.deepcopy(self.requirements)
                row = next(row for row in requirements['issues'] if row['id'] == number)
                row['criteria'][0].update(scope='required', roles=['implementation'])
                self.write(checker.REQUIREMENTS, encoded(requirements))
                base = self.commit()
                with self.assertRaisesRegex(PacketError, f'Issue {number}: approved v0.3.0 exclusion'):
                    checker.requirements(self.root, base, checker.Snapshot(),
                                         product_version='0.3.0-beta')

    def test_applicable_issue_must_have_a_required_criterion(self):
        row = next(row for row in self.requirements['issues'] if row['id'] == 69)
        row['criteria'].append(dict(row['criteria'][0], id='C2', scope='explicit-later-version', roles=[]))
        self.write(checker.REQUIREMENTS, encoded(self.requirements))
        base = self.commit()
        checker.requirements(self.root, base, checker.Snapshot(), product_version='0.3.0-beta')

        row['criteria'][0].update(scope='explicit-later-version', roles=[])
        self.write(checker.REQUIREMENTS, encoded(self.requirements))
        base = self.commit()
        with self.assertRaisesRegex(PacketError, 'Issue 69: applicable v0.3.0 Issue requires'):
            checker.requirements(self.root, base, checker.Snapshot(), product_version='0.3.0-beta')

    def omitted_issue_packet_rejects(self, omitted, previous_count):
        current_requirements = copy.deepcopy(self.requirements)
        current_acceptance = copy.deepcopy(self.acceptance)
        previous_ids = checker.ISSUES - omitted
        self.assertEqual(len(previous_ids), previous_count)
        cases = [
            ('previous groups and criteria', True, True, '13 groups/127 Issues'),
            ('updated groups without new Issue criteria', False, True,
             'reviewed Issues: missing or unexpected IDs'),
            ('updated requirements without new Issue acceptance', False, False,
             'acceptance Issues: missing or unexpected IDs'),
        ]
        for label, old_groups, old_criteria, diagnostic in cases:
            with self.subTest(case=label):
                self.requirements = copy.deepcopy(current_requirements)
                if old_groups:
                    for group in self.requirements['groups'].values():
                        group[:] = [number for number in group if number not in omitted]
                if old_criteria:
                    self.requirements['issues'] = [row for row in self.requirements['issues']
                                                   if row['id'] not in omitted]
                    self.assertEqual({row['id'] for row in self.requirements['issues']}, previous_ids)
                self.write(checker.REQUIREMENTS, encoded(self.requirements))
                self.base = self.commit()
                self.acceptance = copy.deepcopy(current_acceptance)
                self.acceptance['issues'] = [row for row in self.acceptance['issues'] if row['id'] not in omitted]
                self.assertEqual({row['id'] for row in self.acceptance['issues']}, previous_ids)
                self.acceptance['requirements_sha256'] = checker.digest(encoded(self.requirements))
                self.write(checker.ACCEPTANCE, encoded(self.acceptance))
                self.head = self.commit()
                self.refresh_receipts()
                self.reject(diagnostic)

    def test_candidate_cannot_rewrite_criterion_or_exclude_required_work(self):
        self.update_acceptance(lambda x:x['issues'][0]['criteria'][0].update(disposition='explicit-later-version'))
        self.reject('unauthorized exclusion')
        self.write(checker.REQUIREMENTS, encoded(dict(self.requirements, issues=[])))
        self.head=self.commit(); self.refresh_receipts()
        self.reject('unauthorized exclusion')

    def test_missing_stale_evidence_and_unknown_keys_reject(self):
        self.update_acceptance(lambda x:x['issues'][0]['criteria'][0]['evidence']['positive'].update(sha256='0'*64))
        self.reject('stale evidence')
        self.acceptance['extra']='ignored?'; self.write(checker.ACCEPTANCE, encoded(self.acceptance)); self.head=self.commit(); self.refresh_receipts()
        self.reject('expected exactly')

    def test_admitted_removal_fabricated_discharge_and_hidden_pending_reject(self):
        original=copy.deepcopy(self.acceptance)
        for field, value in [('admitted',[]), ('admitted',['QS-2026-01']), ('pending',[])]:
            with self.subTest(field=field,value=value):
                self.acceptance=copy.deepcopy(original); self.update_acceptance(lambda x:x['proof_scope'].update({field:value})); self.reject('proof scope')

    def test_full_conformance_claim_rejects(self):
        self.update_acceptance(lambda x:x['proof_scope'].update(claim='full-conformance')); self.reject('full constitutional')

    def test_v1_cannot_use_scoped_release_readiness(self):
        self.write('Cargo.toml', b'[package]\nname="qleisli"\nversion="1.0.0"\n')
        self.head = self.commit()
        self.env['GITHUB_SHA'] = self.head
        self.reject('gate supports only scoped 0.3.0 product releases')

    def test_tests_model_lanes_and_incomplete_suites_reject(self):
        original=copy.deepcopy(self.needs)
        for lane in ['tests','model']:
            self.needs=copy.deepcopy(original); self.needs['changes']['outputs']['proof_lane']=lane; self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs); self.reject('full proof lane')
        for status in ['skipped','cancelled','failure']:
            self.needs=copy.deepcopy(original); self.needs['check-rust']['result']=status; self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs); self.reject('check-rust')
        self.needs=copy.deepcopy(original); del self.needs['check-rust']; self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs); self.reject('validation dependency')

    def test_wrong_commit_run_attempt_and_digest_reject(self):
        for key in ['commit','tree','run_id','attempt']:
            with self.subTest(key=key):
                self.refresh_job('check-rust', context=dict(self.context, **{key:'wrong'})); self.reject('identity')
        self.refresh_job('check-rust'); (self.directory('check-rust')/'receipt.json').write_bytes(b'{}'); self.reject('producer digest')

    def test_failure_created_report_and_source_only_receipt_reject(self):
        job='check-distribution'; data=json.loads(self.payloads[job]['distribution.json']); data['status']='failed'
        self.payloads[job]['distribution.json']=encoded(data); self.refresh_job(job); self.reject('distribution report')
        self.refresh_receipts(); job='check-lean'; data=json.loads(self.payloads[job]['constitution.json']); data['result']['mode']='source-identity-only'
        self.payloads[job]['constitution.json']=encoded(data); self.refresh_job(job); self.reject('source-only')

    def test_missing_and_corrupted_native_assets_reject(self):
        job='check-lean-kernel'; name=next(iter(self.payloads[job])); original=copy.deepcopy(self.payloads[job])
        del self.payloads[job][name]; self.refresh_job(job); self.reject('native assets')
        self.payloads[job]=original; self.payloads[job][name]+=b'corrupt'; self.refresh_job(job); self.reject('checksum')

    def test_native_source_commit_and_version_mismatch_reject(self):
        job='check-lean-kernel'; name=next(iter(self.payloads[job])); original=self.payloads[job][name]
        for field, value in [('source_commit','0'*40), ('package_version','0.2.9')]:
            payload={key:file.data for key,file in checker.archive_bytes(original,prefix=name[:-7]).items()}
            record=json.loads(payload['distribution.json']); record[field]=value; payload['distribution.json']=encoded(record)
            raw=archive(payload,name[:-7]+'/'); self.payloads[job]={name:raw,name+'.sha256':f'{checker.digest(raw)}  {name}\n'.encode()}; self.refresh_job(job); self.reject('source/version/target')

    def test_receipt_path_escape_and_symlink_reject(self):
        self.refresh_job('check-rust',files={'../escape':'0'*64}); self.reject('path must')
        self.refresh_job('check-rust'); path=self.directory('check-rust')/'receipt.json'; raw=path.read_bytes(); path.unlink(); target=Path(self.temp.name)/'outside'; target.write_bytes(raw); path.symlink_to(target); self.reject('cannot read')

    def test_changed_record_during_check_rejects(self):
        original=checker.artifacts
        def changing(*args):
            result=original(*args)
            path=self.directory('check-lean')/'constitution.json'; path.write_bytes(path.read_bytes()+b' ')
            return result
        with patch.object(checker,'artifacts',side_effect=changing): self.reject('changed during checking')

    def test_dirty_candidate_and_trusted_sha_mismatch_reject(self):
        self.env['GITHUB_SHA']='0'*40; self.reject('hosted commit')
        self.env['GITHUB_SHA']=self.head; self.write('untracked.txt',b'new'); self.reject('candidate is dirty')

    def test_ignored_file_cannot_supply_candidate_evidence(self):
        self.write('.gitignore',b'ignored-evidence.txt\n')
        self.write('ignored-evidence.txt',b'not part of the candidate commit')
        self.update_acceptance(lambda x:x['issues'][0]['criteria'][0]['evidence'].update(positive=self.ref('ignored-evidence.txt')))
        self.reject('exact tracked Git blob')

    def test_wrong_tag_manual_request_and_untrusted_digest_reject(self):
        self.env.update(GITHUB_EVENT_NAME='push',GITHUB_REF='refs/tags/v0.2.9')
        self.reject('tag and product version')
        self.env.update(GITHUB_EVENT_NAME='workflow_dispatch',RELEASE_READINESS='false')
        self.reject('explicitly requested')
        self.env['RELEASE_READINESS']='true'
        del self.needs['check-lean']['outputs']['release_receipt_sha256']
        self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs)
        self.reject('missing trusted producer digest')

    def test_unknown_fields_duplicate_json_and_schema_coercions_reject(self):
        original=copy.deepcopy(self.acceptance)
        for field,value in [('version', True), ('identities', dict(checker.IDENTITIES,qrate_schema='2')),
                            ('identities', dict(checker.IDENTITIES,native_protocol='qleisli.qirf-native 1')),
                            ('identities', dict(checker.IDENTITIES,native_protocol='qleisli.qirf-native 2')),
                            ('command',['sh','arbitrary'])]:
            with self.subTest(field=field):
                self.acceptance=copy.deepcopy(original); self.update_acceptance(lambda x:x.update({field:value})); self.reject('unknown|coordinates|exactly')
        self.write(checker.ACCEPTANCE,b'{"format": "qleisli.release-acceptance", "format": "duplicate"}')
        self.head=self.commit(); self.refresh_receipts(); self.reject('duplicate JSON field')

    def test_live_receipt_uses_fixed_verifier_and_rechecks_inputs(self):
        path=Path(self.temp.name)/'live.json'
        bound_result = dict(self.constitution_result(), mode='current-Lean-replay')
        with patch('check_constitution.check_constitution',return_value=bound_result) as verifier:
            checker.record_constitution(self.root,path,self.env)
            verifier.assert_called_once_with(self.root,verify_lean=True)
        record=json.loads(path.read_bytes())
        self.assertEqual(record['ledger_sha256'],self.ref(checker.LEDGER)['sha256'])
        self.assertEqual(record['result']['ledger_sha256'],record['ledger_sha256'])
        self.assertEqual(record['result']['mode'],'current-Lean-replay')
        with self.assertRaisesRegex(PacketError,'outside candidate'):
            checker.record_constitution(self.root,self.root/'bad-output.json',self.env)
        def change(*args,**kwargs):
            self.write(checker.LEDGER,b'{}')
            return bound_result
        with patch('check_constitution.check_constitution',side_effect=change), self.assertRaisesRegex(ValueError,'candidate is dirty'):
            checker.record_constitution(self.root,Path(self.temp.name)/'changed.json',self.env)

    def test_live_producer_rejects_missing_or_different_validated_ledger_digest(self):
        bound = dict(self.constitution_result(), mode='current-Lean-replay')
        other_bytes = (self.root / checker.LEDGER).read_bytes() + b'\n'
        for digest in [None, checker.digest(other_bytes)]:
            result = dict(bound)
            if digest is None:
                del result['ledger_sha256']
            else:
                result['ledger_sha256'] = digest
            output = Path(self.temp.name) / ('missing.json' if digest is None else 'different.json')
            with self.subTest(digest=digest), patch('check_constitution.check_constitution', return_value=result):
                with self.assertRaisesRegex(PacketError, 'validated different ledger bytes'):
                    checker.record_constitution(self.root, output, self.env)
                self.assertFalse(output.exists(), 'a mismatched validation must not create a receipt')

    def test_readiness_rejects_temporary_validator_ledger_even_with_matching_receipt(self):
        self.add_exactness_supplement()
        bound = self.constitution_result()
        # The simulated validator inspected a different byte identity while the
        # outer candidate and both before/after reads stayed unchanged. Counts
        # and a mutually consistent producer receipt cannot bridge this gap.
        other_bytes = (self.root / checker.LEDGER).read_bytes() + b'\n'
        for digest in [None, checker.digest(other_bytes)]:
            result = dict(bound)
            if digest is None:
                del result['ledger_sha256']
            else:
                result['ledger_sha256'] = digest
            proof = json.loads(self.payloads['check-lean']['constitution.json'])
            proof['result'] = dict(result, mode='current-Lean-replay')
            self.payloads['check-lean']['constitution.json'] = encoded(proof)
            self.refresh_job('check-lean')
            with self.subTest(digest=digest), patch.object(checker, 'version_plan', return_value={}), \
                    patch('check_constitution.check_constitution', return_value=result):
                with self.assertRaisesRegex(PacketError, 'validated different ledger bytes'):
                    checker.check(self.root, base_ref=self.base, env=self.env, evidence=self.evidence)

    def cli(self, *args, env=None):
        # Preserve OS/tool lookup, but supply trust context only from this test.
        # An empty override must not re-import the caller's hosted CI context.
        actual={key:value for key,value in os.environ.items() if not key.startswith(('GITHUB_','RELEASE_'))}
        actual.update(self.env if env is None else env)
        return subprocess.run([sys.executable,str(SCRIPT),'--root',str(self.root),*args],env=actual,capture_output=True,text=True)

    def test_actual_cli_rejects_missing_context_and_unreviewed_requirements(self):
        # Reproduce ambient PR-job variables even when this suite runs locally.
        ambient=dict(self.env,GITHUB_EVENT_NAME='pull_request',GITHUB_REF='refs/pull/1/merge',
                     GITHUB_JOB='check-docs',RELEASE_TRUSTED_BASE=self.base)
        with patch.dict(os.environ,ambient):
            result=self.cli('--base-ref',self.base,env={})
        self.assertNotEqual(result.returncode,0); self.assertIn('trusted same-run',result.stderr)
        self.git('rm', checker.REQUIREMENTS)
        empty = self.commit()
        self.write('release/candidate-note.txt', b'Synthetic candidate after the requirements base.\n')
        self.head = self.commit()
        self.env['GITHUB_SHA'] = self.head
        result = self.cli('--base-ref', empty)
        self.assertNotEqual(result.returncode, 0)
        self.assertIn('missing reviewed release/requirements.json', result.stderr)

    def test_release_entry_points_do_not_log_an_unresolved_requirements_selector(self):
        self.assertEqual(checker.resolve_requirements_commit(self.root, self.base), self.base)
        unknown_commit = "f" * 40
        env = os.environ | self.env | {"RELEASE_TRUSTED_BASE": unknown_commit}
        for script, args in (
            (SCRIPT, []),
            (ROOT / "scripts/check_constitution.py", ["--require-release-ready"]),
        ):
            with self.subTest(script=script.name):
                result = subprocess.run([sys.executable, str(script), "--root", str(self.root), *args],
                                        env=env, capture_output=True, text=True)
                self.assertEqual(result.returncode, 1)
                self.assertEqual(result.stdout, "")
                self.assertIn("trusted base is not a commit", result.stderr)
                self.assertNotIn(unknown_commit, result.stderr)

    def test_actual_cli_producer_binds_bytes_and_rejects_wrong_job(self):
        output=Path(self.temp.name)/'producer'; env=dict(self.env,GITHUB_JOB='check-rust',GITHUB_OUTPUT=str(Path(self.temp.name)/'outputs'))
        inputs=Path(self.temp.name)/'rust-inputs';inputs.mkdir()
        for name,raw in self.rust_inputs['check-rust'].items(): (inputs/name).write_bytes(raw)
        needs={'changes':self.needs['changes']}
        for part in ('differential','remaining'):
            needs['check-rust-'+part]=dict(result='success',outputs=dict(source_head=self.context['commit'],
                source_tree=self.context['tree'],source_run_id=self.context['run_id'],source_attempt=self.context['attempt'],
                rust_receipt_sha256=checker.digest(self.rust_inputs['check-rust'][part+'.json'])))
        env['RUST_NEEDS_JSON']=json.dumps(needs)
        result=self.cli('--record-job','check-rust','--rust',str(inputs),'--output',str(output),env=env); self.assertEqual(result.returncode,0,result.stderr)
        raw=(output/'receipt.json').read_bytes(); self.assertEqual(Path(env['GITHUB_OUTPUT']).read_text(),f'release_receipt_sha256={checker.digest(raw)}\n')
        result=self.cli('--record-job','check-docs','--output',str(output),env=env); self.assertNotEqual(result.returncode,0); self.assertIn('wrong producer',result.stderr)

    def test_rust_parent_cannot_replace_both_actual_children_with_old_empty_or_partial_receipts(self):
        original=copy.deepcopy(self.payloads['check-rust'])
        for payload in ({}, {name:raw for name,raw in original.items() if name!='rust-differential.json'}):
            self.payloads['check-rust']=payload;self.refresh_job('check-rust')
            self.reject('complete Rust producer pair')
        self.payloads['check-rust']=original;self.refresh_job('check-rust')
        changed=json.loads(original['rust-differential.json']);changed['context']['attempt']='1'
        self.payloads['check-rust']['rust-differential.json']=encoded(changed);self.refresh_job('check-rust')
        self.reject('Rust producer identity')

    def test_legacy_cli_delegates_instead_of_pending_obligation_placeholder(self):
        script=ROOT/'scripts/check_constitution.py'
        env={key:value for key,value in os.environ.items() if not key.startswith(('GITHUB_','RELEASE_'))}
        result=subprocess.run([sys.executable,str(script),'--require-release-ready'],env=env,capture_output=True,text=True)
        self.assertEqual(result.returncode,1); self.assertIn('trusted base',result.stderr); self.assertNotIn('three broader binding interpretations remain pending',result.stderr)

    def test_smoke_workflow_cannot_issue_release_receipts(self):
        workflow = (ROOT / '.github/workflows/ci.yml').read_text()
        for command in ('--record-job', '--record-constitution', 'uses: ./.github/actions/release-receipt',
                        'release-readiness:', 'QPTL:docs'):
            self.assertNotIn(command, workflow)
        self.assertIn('--smoke', workflow)
        self.needs['changes']['outputs']['profile'] = 'smoke'
        self.env['RELEASE_NEEDS_JSON'] = json.dumps(self.needs)
        self.reject('unknown profile')

    def test_julia_and_qptl_cannot_be_skipped_in_release_evidence(self):
        for job in ('check-julia', 'check-qptl'):
            with self.subTest(job=job):
                original=self.needs[job]
                try:
                    self.needs[job]=dict(result='skipped', outputs={})
                    self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs)
                    self.reject(job)
                finally:
                    self.needs[job]=original
                    self.env['RELEASE_NEEDS_JSON']=json.dumps(self.needs)

    def test_corpus_runs_representative_checks_for_every_ci_profile(self):
        local = (ROOT / 'scripts/validate_local.sh').read_text()
        self.assertIn('check_input_corpus.py target/debug/qleisli --quick', local)
        producer=(ROOT/'.github/actions/rust-producer/action.yml').read_text()
        self.assertIn('uses: ./.github/actions/rust-suite',producer)
        text=(ROOT/'.github/actions/rust-suite/action.yml').read_text()
        self.assertIn("if: inputs.profile == 'latest' && inputs.partition != 'differential'",text)
        block=text.split('      id: corpus\n')[1].split('    - name: Retain actual corpus mode')[0]
        self.assertNotIn('CORPUS_FULL',block)
        command=textwrap.dedent(block.split('      run: |\n')[1])
        with tempfile.TemporaryDirectory(prefix='qleisli-corpus-ci-') as directory:
            root=Path(directory)
            arguments=root/'arguments.txt'
            python=root/'python3'
            python.write_text('#!/bin/sh\nprintf \'%s\\n\' "$@" > "$CORPUS_TEST_ARGS"\n')
            python.chmod(0o755)
            for event, ref, head, full in (
                ('workflow_dispatch','refs/heads/codex/v0.3.0-foundation','', 'false'),
                ('push','refs/tags/v0.3.0','', 'true'),
                ('pull_request','refs/pull/1/merge','codex/release-0.3.0', 'true'),
                ('pull_request','refs/pull/1/merge','release/0.3.0', 'true'),
                ('workflow_dispatch','refs/heads/main','', 'true'),
            ):
                with self.subTest(event=event,ref=ref,head=head):
                    env=dict(os.environ,PATH=directory+os.pathsep+os.environ['PATH'],
                             RUNNER_TEMP=directory,CORPUS_TEST_ARGS=str(arguments),
                             GITHUB_EVENT_NAME=event,GITHUB_REF=ref,GITHUB_HEAD_REF=head,
                             CORPUS_FULL=full,INPUT_VALIDATION='full',INPUT_RELEASE_READINESS='true')
                    subprocess.run(['bash','-e','-c',command],env=env,check=True,capture_output=True)
                    self.assertEqual(arguments.read_text().splitlines(),[
                        'scripts/check_input_corpus.py','target/debug/qleisli','--quick',
                        '--report',str(root/'corpus.json')])
        retained=text.split('    - name: Retain actual corpus mode')[1].split('    - name: Run strict')[0]
        self.assertIn('if: always()',retained)
        self.assertIn('corpus-${{ github.sha }}-${{ github.run_attempt }}',retained)


class StablePreTagRecord(unittest.TestCase):
    def test_next_pair_rechecks_identity_with_fresh_tag_digests(self):
        import stable_readiness as stable

        context = dict(repository="MGYamada/Qleisli", commit="a" * 40, tree="b" * 40,
                       run_id="17", attempt="1", event="push")
        prior = dict(context, event="workflow_dispatch", run_id="16", attempt="2")
        expected = dict(format="qleisli.v031-pre-tag-pair", version=1, context=context,
                        product_version="0.3.1", requirements_base="1" * 40,
                        requirements_sha256="2" * 64, approval_commit="3" * 40,
                        companion_commit="4" * 40, companion_lock_sha256="5" * 64,
                        std_manifest_sha256="sha256:" + "6" * 64,
                        artifacts_sha256=dict(crate="7" * 64, site_manifest="8" * 64))
        record = dict(expected, context=prior, artifacts_sha256=dict(crate="9" * 64, site_manifest="0" * 64))
        with patch("stable_readiness._load_previous_record", return_value=(copy.deepcopy(record), prior)) as load:
            env = dict(RELEASE_PRETAG_RUN_ID="16", RELEASE_PRETAG_ATTEMPT="2")
            stable.previous_next_pair(env, context, expected)
            load.assert_called_once_with(env, context, "v0.3.1-pre-tag-pair", None)
            for updates, diagnostic in (
                ({"context": dict(prior, tree="0" * 40)}, "does not match"),
                ({"context": dict(prior, attempt="1")}, "does not match"),
                ({"product_version": "0.3.0"}, "does not match"),
                ({"requirements_base": "0" * 40}, "does not match"),
                ({"requirements_sha256": "0" * 64}, "does not match"),
                ({"approval_commit": "0" * 40}, "does not match"),
                ({"companion_commit": "0" * 40}, "does not match"),
                ({"companion_lock_sha256": "0" * 64}, "does not match"),
                ({"artifacts_sha256": {"crate": "0" * 64}}, "missing or invalid artifact digests"),
                ({"artifacts_sha256": {"crate": "invalid", "site_manifest": "0" * 64}},
                 "missing or invalid artifact digests"),
            ):
                with self.subTest(changes=updates), self.assertRaisesRegex(PacketError, diagnostic):
                    load.return_value = dict(record, **updates), prior
                    stable.previous_next_pair(env, context, expected)

    def test_prior_attempt_and_artifact_must_match_even_for_a_successful_tag(self):
        import zipfile
        import stable_readiness as stable

        commit = "a" * 40
        repo = "MGYamada/Qleisli"
        ctx = dict(repository=repo, commit=commit, tree="b" * 40, run_id="17",
                   attempt="1", event="push")
        tag = dict(format="qleisli.stable-pre-tag", version=1, context=ctx,
                   product_version="0.3.0", requirements_base="c" * 40, baseline_sha256="d" * 64,
                   supplement_sha256="e" * 64, companion_commit="f" * 40)
        prior = dict(ctx, event="workflow_dispatch", run_id="16", attempt="2")
        name = stable.artifact_name(prior)
        start, done = "2026-11-22T10:00:00Z", "2026-11-22T09:59:00Z"
        env = dict(RELEASE_PRETAG_RUN_ID="16", RELEASE_PRETAG_ATTEMPT="2")
        base = f"repos/{repo}/actions"
        previous = f"{base}/runs/16"
        endpoints = {
            f"{base}/runs/17": dict(id=17, event="push", repository=dict(full_name=repo),
                                    head_sha=commit, path=stable.WORKFLOW_PATH, workflow_id=777,
                                    created_at=start),
            f"{previous}/attempts/2": dict(id=16, run_attempt=2, event="workflow_dispatch",
                                           head_branch="main", path=stable.WORKFLOW_PATH, workflow_id=777,
                                           head_repository=dict(full_name=repo), head_sha=commit,
                                           conclusion="success", status="completed", updated_at=done),
            f"{previous}/attempts/2/jobs?per_page=100": dict(jobs=[
                dict(name="release-readiness", conclusion="success", completed_at=done)]),
        }
        for product, wanted, configure in (
            ("0.3.0", None, {}),
            ("0.3.0-beta", "pre-tag record does not match", {}),
            ("0.3.0", "separate reviewed pre-tag", {"RELEASE_PRETAG_RUN_ID": ""}),
            ("0.3.0", "pre-tag record does not match", {"supplement_sha256": "0" * 64}),
            ("0.3.0", "pre-tag record does not match", {"companion_commit": "0" * 40}),
            ("0.3.0", "missing or expired pre-tag", {"expired": True}),
            ("0.3.0", "pre-tag release gate did not complete", {"gate_conclusion": "failure"}),
        ):
            with self.subTest(product=product, change=configure):
                record = dict(tag, context=prior, product_version=product)
                record.update({k: v for k, v in configure.items() if k in record})
                buffer = io.BytesIO()
                with zipfile.ZipFile(buffer, "w") as out:
                    out.writestr("stable-pre-tag.json", encoded(record))
                blob = buffer.getvalue()
                rows = dict(artifacts=[dict(id=50, name=name, expired=configure.get("expired", False),
                                            size_in_bytes=len(blob), digest=f"sha256:{checker.digest(blob)}",
                                            workflow_run=dict(id=16, head_sha=commit))])
                entries = dict(endpoints)
                if "gate_conclusion" in configure:
                    entries[f"{previous}/attempts/2/jobs?per_page=100"] = dict(jobs=[
                        dict(name="release-readiness", conclusion=configure["gate_conclusion"], completed_at=done)])
                entries[f"{previous}/artifacts?name={name}&per_page=100"] = rows
                entries[f"{base}/artifacts/50/zip"] = blob

                def api(path):
                    value = entries[path]
                    return encoded(value) if isinstance(value, dict) else value

                current_env = dict(env, **{k: v for k, v in configure.items() if k in env})
                if wanted:
                    with self.assertRaisesRegex(checker.PacketError, wanted):
                        stable.previous_record(current_env, ctx, tag, api)
                else:
                    stable.previous_record(current_env, ctx, tag, api)


if __name__=='__main__':
    unittest.main()
