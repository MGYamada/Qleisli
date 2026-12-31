"""Disposable v0.3.6 fixtures. Only tests mint these keys and observations.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import contextlib
from copy import deepcopy
from dataclasses import replace
import io
import json
from pathlib import Path
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import test_v033_acquisition as fixtures
import verify_v033_acquisition as base
import verify_v036_acquisition as auth
import v036_review as review
import v036_public_read as web
import stage_v036_support as support
from v036_review import DAY, TARGETS, digest, encode, identity

PINS = dict(zip(review.REVISIONS, [letter * 40 for letter in "abcd"], strict=True))


class Fixture(contextlib.ExitStack):
    def __init__(self, phase="pair_initial", route="crates_io", *, revisions=None):
        super().__init__()
        self.phase, self.route = phase, route
        self.revisions = dict(PINS if revisions is None else revisions)
        self.inputs = {}
        try:
            for target in TARGETS:
                self.inputs[target] = self.host(target)
            self.clock.return_value = 140
            self.signers = {}
            self.owner = self.role(review.DECISION)
            self.observer = self.role(review.OBSERVATION)
            self.plan = self.rebuild()
        except BaseException:
            self.close()
            raise

    def host(self, target):
        f = fixtures.Acquisition()
        self.callback(f.doCleanups)
        f.verifier = auth
        f.setUp()
        self.clock = f.now
        if self.inputs:
            first = self.inputs[TARGETS[0]]
            f.signer = first.signer
            f.args.key = first.args.key
            f.policy["key_sha256"] = first.policy["key_sha256"]
        f.policy.update(source_commit=self.revisions["qleisli"], max_offline_seconds=DAY)
        f.snap["test_scope"]["max_offline_seconds"] = DAY
        f.snap["expires_at"] = f.rev["expires_at"] = 100 + DAY
        f.advance("public", "candidate")
        f.route("candidate", target, target)
        f.advance("pair", self.route)
        f.route(self.route, target, base.MUSL if self.route == "prebuilt" and target == base.GNU else target)
        f.rev["issued_at"] = 102
        f.snap["executables"]["qlirgo"] = fixtures.identity(target + self.route)
        if self.phase in ("pair_replay", "installed"):
            self.issue(f)
        if self.phase == "installed":
            self.activate(f)
        f.sign()
        return f

    @staticmethod
    def issue(f):
        issued = dict(schema=1, issued_at=130)
        for name, mode in (("online", "online"), ("offline", "fresh_offline")):
            r = f.receipt("pair", mode, 125, f.snap["candidate_id"])
            r["subject"]["public_id"] = f.snap["public_id"]
            issued[name] = r
        f.policy["replay_sha256"] = f.put("issued.json", encode(issued))

    @staticmethod
    def activate(f):
        f.policy["stage"] = "installed"
        for k in base.BUILDS:
            del f.policy[k]
        del f.snap["test_scope"]
        f.snap.update(schema=1, pair_id=f.policy.pop("replay_sha256"))
        (f.root / "issued.json").unlink()
        (f.root / "previous-replay.json").unlink()

    def advance_phase(self):
        """Keep the original trial bytes when moving between synthetic reviews."""
        self.phase = {"pair_initial": "pair_replay", "pair_replay": "installed"}[self.phase]
        for f in self.inputs.values():
            (self.issue if self.phase == "pair_replay" else self.activate)(f)
            f.sign()
        self.plan = self.rebuild()

    def rebuild(self, **options):
        docs = {k: f.args for k, f in self.inputs.items()}
        return review.plan(self.revisions, self.phase, self.route, docs, **options)

    def role(self, namespace):
        signer = self.inputs[TARGETS[0]].root / namespace
        subprocess.run(["/usr/bin/ssh-keygen", "-q", "-t", "ed25519", "-N", "", "-C",
                        "fixture", "-f", signer], check=True)
        self.signers[namespace] = signer
        return signer.with_suffix(".pub").read_bytes()

    def sign(self, data, namespace):
        raw = encode(data)
        signature = subprocess.run(["/usr/bin/ssh-keygen", "-Y", "sign", "-f",
                                    self.signers[namespace], "-n", namespace],
                                   input=raw, capture_output=True, check=True).stdout
        return review.Signed(raw, signature)

    def scope(self, history=()):
        return review.recovery(self.plan, history, self.owner, self.observer, self.verify, 140, [])

    def decision(self, history=(), **changes):
        proposal = dict(self.scope(history).proposal, issued_at=135,
                        operation="read_and_measure", reads=self.plan["reads"])
        return self.sign(proposal | changes, review.DECISION)

    def interrupted(self, records, missing, *, history=(), run=123, issued_at=130):
        signed = self.decision(history, issued_at=issued_at)
        cells = review.cells(self.plan)
        unmeasured = tuple(dict(target=cells[i][0], mode=cells[i][1], reason="acquisition_interrupted",
                                runner=f"stopped-{run}-{i}", job=run * 10 + i, attempt=1)
                           for i in missing)
        return review.Interrupted(run, digest(signed.raw), signed, tuple(records), unmeasured)

    def grant(self, signed):
        return review.authorize(self.plan, signed, self.owner, digest(signed.raw), 140)

    def record(self, index, run=123, **changes):
        target, mode = review.cells(self.plan)[index]
        h = self.plan["hosts"][target]
        raw = encode(dict(native="fixture", target=target, mode=mode, passed=True))
        record = dict(plan_id=identity(self.plan), phase=self.phase, route=self.route, target=target,
                      mode=mode, package_id=h["package_id"], build_id=h["build_id"], receipt=digest(raw),
                      run=run, job=index + 200, attempt=1, runner="host-" + str(index),
                      fresh=True, started=136, completed=139, outcome="success")
        return self.sign(record | changes, review.OBSERVATION), raw

    @staticmethod
    def verify(raw, record, host):
        return raw == encode(dict(native="fixture", target=host["target"], mode=record["mode"], passed=True))


class PublicRead(unittest.TestCase):
    date = "Wed, 30 Dec 2026 03:53:44 GMT"

    def test_anonymous_latest_and_ordinary_asset_urls(self):
        for repo in web.REPOS:
            calls, log, delays = [], [], []
            def read(url, limit, timeout):
                calls.append(url)
                tag = "v0.3.5" if len(calls) == 1 else "v0.3.6"
                return web.Response(0, 200, b"page" if url.endswith("/latest") else b"blob", self.date, tag=tag)
            web.latest(repo, "example.tar.gz", digest(b"blob"), log, read=read, wait=delays.append)
            self.assertEqual(delays, [2])
            self.assertEqual(calls, [f"https://github.com/MGYamada/{repo}/releases/" + s for s in
                                      ("latest", "latest", "download/v0.3.6/example.tar.gz",
                                       "latest/download/example.tar.gz")])
            self.assertEqual(log[-1]["sha256"], digest(b"blob"))
            self.assertTrue(all(e["date"] == self.date for e in log))

    def test_stale_stops_and_corrupt_bytes_never_retry(self):
        for response, count in [(web.Response(0, 200, b"stale", self.date, tag="v0.3.5"), 3),
                                (web.Response(0, 200, b"different", self.date, tag="v0.3.6"), 2),
                                (web.Response(0, 200, b"asset", "garbage", tag="v0.3.6"), 1),
                                (web.Response(22, 404), 1)]:
            log = []
            with self.assertRaises(ValueError):
                web.latest("Qleisli", "a.pkg", digest(b"asset"), log,
                           read=lambda *_: response, wait=lambda _: None)
            self.assertEqual(len(log), count)

    def test_curl_keeps_only_final_headers_and_never_the_redirect(self):
        from pathlib import Path
        from unittest.mock import patch
        def curl(cmd, *, capture_output, env, timeout):
            self.assertEqual(env, {"LC_ALL": "C"})
            self.assertTrue(capture_output)
            self.assertNotIn("--retry", cmd)
            head = Path(cmd[cmd.index("--dump-header") + 1])
            head.write_bytes(("HTTP/2 302\r\nRetry-After: 9\r\nLocation: signed-path\r\n\r\n"
                              "HTTP/2 429\r\nDate: " + self.date + "\r\nRetry-After: 3\r\n").encode())
            return subprocess.CompletedProcess(cmd, 22, b"429\nhttps://private/signed-path", b"credential")
        with patch.object(web.subprocess, "run", side_effect=curl):
            result = web.get("https://github.com/MGYamada/qlirgo/releases/latest", 1000, 10)
            self.assertEqual(result, web.Response(22, 429, b"", self.date, "3"))
            with self.assertRaises(ValueError):
                web.get("https://token@github.com/MGYamada/Qleisli", 1000, 10)


class Review(unittest.TestCase):
    def test_only_the_frozen_version_plan_may_supply_support_inputs(self):
        for count, kind in ((24, "version-only"), (25, "review-required")):
            with self.subTest(count=count, kind=kind), tempfile.TemporaryDirectory() as directory, \
                    patch.object(support.release, "version_plan", return_value={str(i): "" for i in range(count)}), \
                    patch.object(support.release, "inventory_plan", return_value=({}, [dict(classification=kind)] * 3)):
                with self.assertRaisesRegex(ValueError, "unreviewed source"):
                    support.synchronize(Path(directory))
                self.assertEqual(list(Path(directory).iterdir()), [])

    def test_compare_six_verified_plans_without_equating_companion_builds(self):
        plans = []
        revisions = dict(PINS, qleisli=support.PROJECTION)
        for route in review.ROUTES:
            with Fixture(route=route, revisions=revisions) as fx:
                plans.append(fx.plan)
                for _ in range(2):
                    fx.advance_phase()
                    plans.append(fx.plan)
        result = review.review_set(reversed(plans))
        self.assertIs(result["release_authority"], False)
        self.assertEqual(result["required_observations"], 30)
        self.assertEqual([r["plan_id"] for r in result["reviews"]], list(map(identity, plans)))
        self.assertEqual(sum("parent" in r for r in result["reviews"]), 4)
        for bad in (plans[1:], plans + plans[0:1]):
            with self.assertRaises(ValueError):
                review.review_set(bad)
        for section, key in (("packages", "support_crate"), ("packages", "upstream_asset"),
                             ("signed", "requirements"), ("executables", "kernel"),
                             ("executables", "qleisli"), ("parents", "public_id"), ("revisions", "qlirgo")):
            with self.subTest(section=section, key=key):
                modified = deepcopy(plans)
                for item in modified[3:]:
                    obj = item if section == "revisions" else item["hosts"][TARGETS[0]]
                    obj[section][key] = "different"
                with self.assertRaisesRegex(ValueError, "across routes"):
                    review.review_set(modified)

    def test_reject_signed_disagreements_on_shared_inputs_only(self):
        for route in review.ROUTES:
            for field in ("std", "support", "companion"):
                with self.subTest(route=route, field=field), Fixture("installed", route) as fx:
                    t = TARGETS[1]
                    f = fx.inputs[t]
                    if field == "std":
                        f.compat["std_content_id"] = f.snap["std_content_id"] = digest(b"other std")
                    else:
                        name = "support_crate" if field == "support" else "companion_asset"
                        f.snap[name] = fixtures.identity("other")
                        getattr(f.args, field).write_bytes(b"other")
                        if field == "support":
                            f.compat["support_crate_sha256"] = digest(b"other")
                    f.sign()
                    auth.verify_pair(f.args, phase=fx.phase, route=route, target=t)
                    if field == "companion" and route == "prebuilt":
                        self.assertNotEqual(fx.plan, fx.rebuild())
                    else:
                        with self.assertRaisesRegex(ValueError, "across hosts"):
                            fx.rebuild()

    def test_link_each_phase_to_the_independently_pinned_prior_review(self):
        for route in review.ROUTES:
            with Fixture("pair_initial", route) as fx:
                initial = fx.plan
                for phase in ("pair_replay", "installed"):
                    parent = fx.plan
                    fx.advance_phase()
                    self.assertEqual(fx.phase, phase)
                    link = review.predecessor(fx.plan, parent, identity(parent))
                    self.assertEqual(link["phase"], parent["phase"])
                    self.assertIn("/phase", link["changed"])
                    with self.assertRaisesRegex(ValueError, "parent plan"):
                        review.predecessor(fx.plan, parent, digest(b"different"))
                    for field in ("route", "phase"):
                        with self.assertRaisesRegex(ValueError, "parent phase"):
                            review.predecessor(fx.plan | {field: "other"}, parent, identity(parent))
                    for target in TARGETS:
                        host = fx.plan["hosts"][target]
                        self.assertEqual(host["windows"]["snapshot"]["issued_at"], 120)
                        self.assertEqual(host["windows"]["revocations"]["issued_at"], 102)
                        for path in (("executables", "qlirgo"), ("packages", "companion_asset"),
                                     ("parents", "candidate_id"), ("signed", "requirements"),
                                     ("signed", "snapshot") if phase == "pair_replay" else ("parents", "pair_id")):
                            modified = deepcopy(fx.plan)
                            modified["hosts"][target][path[0]][path[1]] = digest(b"changed")
                            with self.subTest(route=route, target=target, field=path), self.assertRaises(ValueError):
                                review.predecessor(modified, parent, identity(parent))
                with self.assertRaisesRegex(ValueError, "parent phase"):
                    review.predecessor(fx.plan, initial, identity(initial))
                host = fx.inputs[TARGETS[1]]
                host.snap["executables"]["qlirgo"] = fixtures.identity("rebuild")
                host.sign()
                with self.assertRaisesRegex(ValueError, "executables"):
                    review.predecessor(fx.rebuild(), parent, identity(parent))

    def test_diff_distinguishes_absent_entries_nulls_and_array_elements(self):
        self.assertEqual(review.changes({"a/b": [1, None], "x": None}, {"a/b": [True], "~": None}),
                         ["/a~1b/0", "/a~1b/1", "/x", "/~0"])

    def test_cli_reads_all_six_plans_and_rechecks_the_signed_inputs(self):
        for route in review.ROUTES:
            with Fixture(route=route) as fx:
                prior = None
                for phase in review.PHASES:
                    if prior:
                        fx.advance_phase()
                    self.assertEqual(fx.phase, phase)
                    with self.subTest(phase=phase, route=route), tempfile.TemporaryDirectory() as tmp:
                        prior = self.check_cli(fx, Path(tmp), prior)

    @staticmethod
    def write_inputs(fx, root):
        phase, route = fx.phase, fx.route
        for target, f in fx.inputs.items():
            directory = root / target
            directory.mkdir()
            for source in f.root.glob("*.json"):
                (directory / source.name).write_bytes(source.read_bytes())
            (directory / "authority.pub").write_bytes(f.args.key.read_bytes())
            (directory / "policy.sig").write_bytes(f.args.signature.read_bytes())
        return dict(phase=phase, route=route, revisions=fx.revisions, attempts=3, seconds=30,
                    resources=[], policies={t: f.args.policy_sha256 for t, f in fx.inputs.items()})

    def test_rehearsal_set_rechecks_each_selection_and_original_signature(self):
        with tempfile.TemporaryDirectory() as tmp, contextlib.ExitStack() as active:
            root = Path(tmp)
            pins = root / "selected.json"
            ids, plans = {}, []
            for route in review.ROUTES:
                ids[route] = {}
                fx = active.enter_context(Fixture(route=route))
                if route == "crates_io":
                    first_host = fx.inputs[TARGETS[0]]
                    first_host.rev["expires_at"] -= 5
                    first_host.sign()
                    fx.plan = fx.rebuild()
                for phase in review.PHASES:
                    if fx.phase != phase:
                        fx.advance_phase()
                    folder = root / route / phase
                    folder.mkdir(parents=True)
                    (folder / "inputs.json").write_bytes(encode(self.write_inputs(fx, folder)))
                    ids[route][phase] = identity(fx.plan)
                    plans.append(fx.plan)

            def run(*options):
                stream = io.StringIO()
                args = ["v036_review.py", str(root), "--rehearsal-set", str(pins), *options]
                with patch("sys.argv", args), contextlib.redirect_stdout(stream):
                    review.main()
                return json.loads(stream.getvalue())

            pins.write_bytes(encode(ids))
            self.assertEqual(run(), dict(review.review_set(plans), checked_plan_ids=ids, installed_qualified=False))
            original_read = review.read_plan

            def finish_at(path):
                current = original_read(path)
                if path == root / "prebuilt" / "installed":
                    fx.clock.return_value = completion
                return current

            # Each signature is valid when read. Check the clock again after all six.
            with patch.object(review, "read_plan", finish_at):
                self.assertLess(plans[0]["expires_at"], plans[-1]["expires_at"])
                completion = plans[0]["expires_at"] - 1
                self.assertEqual(run()["checked_plan_ids"], ids)
                for completion in (plans[0]["expires_at"], plans[0]["issued_at"] - 1):
                    fx.clock.return_value = 140
                    with self.assertRaisesRegex(ValueError, "at completion"):
                        run()
                fx.clock.return_value = 140
            with self.assertRaisesRegex(ValueError, "single-plan"):
                run("--previous", str(pins))
            for wrong in ({"crates_io": ids["crates_io"]}, ids | {"crates_io": {}},
                          ids | {"prebuilt": ids["crates_io"]}):
                pins.write_bytes(encode(wrong))
                with self.assertRaises(ValueError):
                    run()
            pins.write_bytes(encode(ids))
            folder = root / "prebuilt" / "installed"
            other = root / "crates_io" / "installed"
            backup = root / "original"

            def swap_routes():
                folder.rename(backup)
                other.rename(folder)
                backup.rename(other)

            swap_routes()
            with self.assertRaisesRegex(ValueError, "wrong selection for directory"):
                run()
            swap_routes()
            spec = folder / "inputs.json"
            original = spec.read_bytes()
            spec.write_bytes(encode(json.loads(original) | {"seconds": 29}))
            with self.assertRaisesRegex(ValueError, "prebuilt/installed: different plan"):
                run()
            spec.write_bytes(original)
            (folder / TARGETS[-1] / "policy.sig").write_bytes(b"invalid")
            with self.assertRaises((ValueError, subprocess.CalledProcessError)):
                run()

    def check_cli(self, fx, root, prior):
        spec = self.write_inputs(fx, root)

        def run(*options):
            (root / "inputs.json").write_bytes(encode(spec))
            stream = io.StringIO()
            with patch("sys.argv", ["v036_review.py", str(root), *options]), contextlib.redirect_stdout(stream):
                review.main()
            return json.loads(stream.getvalue())

        first = run()
        self.assertEqual(first, review.review(fx.plan))
        with patch.object(review, "read_plan", return_value=fx.plan):
            fx.clock.return_value = fx.plan["expires_at"]
            with self.assertRaisesRegex(ValueError, "at completion"):
                run()
            fx.clock.return_value = 140
        if prior:
            parent = root / "parent.json"
            parent.write_bytes(encode(prior))
            options = ("--parent", str(parent), "--parent-id")
            linked = run(*options, prior["plan_id"])
            link = review.predecessor(fx.plan, prior["plan"], prior["plan_id"])
            self.assertEqual(linked, dict(first, parent=link))
            with self.assertRaisesRegex(ValueError, "independently selected parent"):
                run(*options, first["plan_id"])
            parent.write_bytes(encode(prior | {"plan": first["plan"]}))
            with self.assertRaisesRegex(ValueError, "inconsistent previous plan"):
                run(*options, prior["plan_id"])
        previous = root / "previous.json"
        previous.write_bytes(encode(first))
        spec["seconds"] = 20
        updated = run("--previous", str(previous))
        self.assertEqual(updated, review.review(fx.rebuild(seconds=20), fx.plan))
        self.assertEqual(updated["changed"], ["/reads/seconds"])
        self.assertEqual(updated, run("--previous", str(previous), "--previous-id", first["plan_id"]))
        with self.assertRaisesRegex(ValueError, "previous plan pin"):
            run("--previous", str(previous), "--previous-id", digest(b"other"))
        with self.assertRaisesRegex(ValueError, "independent pin"):
            run("--parent", str(previous))
        previous.write_bytes(encode(first | {"plan": updated["plan"]}))
        with self.assertRaisesRegex(ValueError, "inconsistent previous plan"):
            run("--previous", str(previous))
        previous.write_bytes(encode(first))
        spec["policies"][TARGETS[-1]] = digest(b"different")
        with self.assertRaisesRegex(ValueError, "untrusted acquisition policy"):
            run("--previous", str(previous))
        return first

    def test_authorizations_at_the_boundary(self):
        for route in review.ROUTES:
            for phase in review.PHASES:
                with Fixture(phase, route) as fx:
                    self.assertEqual(review.review(fx.plan, fx.rebuild())["changed"], [])
                    for target, f in fx.inputs.items():
                        selected = dict(route=route, phase=phase, target=target)
                        verify = lambda: auth.verify_pair(f.args, **selected)
                        fx.clock.return_value = 100 + DAY - 1
                        self.assertEqual(verify()["max_offline_seconds"], DAY)
                        fx.clock.return_value += 1
                        with self.assertRaisesRegex(ValueError, "expired"):
                            verify()
                        fx.clock.return_value = 140
                        for change in [dict(phase=p) for p in review.PHASES if p != phase] + [
                                dict(route=next(r for r in review.ROUTES if r != route)),
                                dict(target=next(t for t in TARGETS if t != target))]:
                            with self.assertRaises(ValueError):
                                auth.verify_pair(f.args, **(selected | change))
                        for limit in (3600, DAY - 1, DAY + 1, True):
                            with self.assertRaises(ValueError):
                                base.check_policy(dict(f.policy, max_offline_seconds=limit),
                                                  auth.VERSION, pair=(phase, route, target))
                        with self.assertRaises(ValueError):
                            base.signed_inputs(f.args, version="0.3.5", pair=(phase, route, target))
                        f.snap["product_version"] = "0.3.5"
                        f.sign()
                        with self.assertRaisesRegex(ValueError, "wrong v0.3.6"):
                            verify()

    def test_plan_changes_and_failed_reads(self):
        with Fixture() as fx:
            self.assertEqual(review.changes(fx.plan, fx.rebuild(seconds=20)), ["/reads/seconds"])
            for kwargs in (dict(attempts=4), dict(attempts=0), dict(attempts=True), dict(seconds=31)):
                with self.assertRaises(ValueError):
                    fx.rebuild(**kwargs)
            item = dict(category="release", url_id=digest(b"url"), sha256=digest(b"asset"), limit=32)
            self.assertEqual(fx.rebuild(resources=[item])["reads"]["resources"], [item])
            for resources in ([item, item], [dict(item, category="install")], [dict(item, limit=True)]):
                with self.assertRaises(ValueError):
                    fx.rebuild(resources=resources)
            f = fx.inputs[TARGETS[0]]
            selected = dict(phase=fx.phase, route=fx.route, target=TARGETS[0])
            f.args.upstream.write_bytes(b"changed!")
            with self.assertRaises(ValueError):
                auth.verify_pair(f.args, **selected)
            f.rev["revoked"] = [f.snap["companion_asset"]["sha256"]]
            f.sign()
            with self.assertRaisesRegex(ValueError, "revoked"):
                fx.rebuild()
            f.rev["revoked"] = []
            f.rev["expires_at"] = f.rev["issued_at"] + DAY + 1
            f.sign()
            with self.assertRaisesRegex(ValueError, "validity"):
                fx.rebuild()

    def test_signed_scope(self):
        with Fixture() as fx:
            signed = fx.decision()
            for now in (134, 100 + DAY):
                with self.assertRaises(ValueError):
                    review.authorize(fx.plan, signed, fx.owner, digest(signed.raw), now)
            with self.assertRaises(ValueError):
                review.authorize(fx.plan, signed, fx.observer, digest(signed.raw), 140)
            for change in [dict(operation="install"), dict(reads=fx.plan["reads"] | {"attempts": 4}),
                           dict(expires_at=100 + DAY + 1), dict(issued_at=False), dict(combine=1),
                           dict(plan_id=digest(b"other")), dict(jobs=[dict(target=TARGETS[0], mode="replay")])]:
                with self.assertRaises(ValueError):
                    fx.grant(fx.decision(**change))
            with self.assertRaises(ValueError):
                review.authorize(fx.plan, signed, fx.owner, digest(b"withdrawn"), 140)
            with self.assertRaises(ValueError):
                fx.grant(review.Signed(signed.raw, signed.signature[:-20]))

    def test_only_original_verified_dispatches_can_supply_remaining_jobs(self):
        with Fixture("installed", "crates_io") as fx:
            first = fx.interrupted([fx.record(i, started=130, completed=131) for i in (0, 2, 4)],
                                   [1, 3, 5])
            second = fx.interrupted([fx.record(i, run=321, started=133, completed=134) for i in (5, 1)],
                                    [3], history=(first,), run=321, issued_at=132)
            history = (first, second)
            scope = fx.scope(history)
            self.assertEqual(scope.proposal["jobs"], [dict(target=TARGETS[1], mode="fresh_offline")])
            self.assertEqual(len(scope.proposal["accepted"]), 5)
            final = fx.grant(fx.decision(history))
            review.check_recovery(scope, final)
            reordered = replace(first, records=first.records[::-1])
            self.assertEqual(fx.scope((reordered, second)), scope)
            changed = replace(second, unmeasured=(dict(scope.proposal["jobs"][0], reason="not_started"),))
            with self.assertRaisesRegex(ValueError, "verified history"):
                review.check_recovery(fx.scope((first, changed)), final)

            for altered in (
                (second,), (second, first), (first, first), (replace(first, run=456),),
                (replace(first, approval_id=digest(b"withdrawn")),),
                (replace(first, approval=review.Signed(first.approval.raw, b"bad")),),
                (first, replace(second, run=first.run)),
                (first, replace(second, records=second.records[:1])),
                (first, replace(second, records=first.records[:2])),
                (first, replace(second, unmeasured=(first.unmeasured[0],))),
                (first, replace(second, unmeasured=(dict(second.unmeasured[0], reason="product_failure"),))),
                (first, replace(second, unmeasured=(dict(second.unmeasured[0], job=200),))),
                (first, replace(second, unmeasured=(dict(second.unmeasured[0], attempt=True),))),
                (first, replace(second, unmeasured=(dict(second.unmeasured[0], runner="host-2"),))),
                (first, replace(second, records=((second.records[0][0], b"altered"), second.records[1]))),
            ):
                with self.assertRaises(ValueError):
                    fx.scope(altered)
            for fields in (dict(issued_at=131), dict(expires_at=140), dict(operation="publish"),
                           dict(observer=digest(b"another")), dict(jobs=[])):
                approval = fx.decision(**(dict(issued_at=130) | fields))
                with self.assertRaises(ValueError):
                    fx.scope((replace(first, approval=approval, approval_id=digest(approval.raw)),))
            with self.assertRaises(ValueError):
                review.recovery(fx.plan, (), fx.owner, fx.observer, fx.verify, 100 + DAY, [])
            short = fx.decision(issued_at=130, expires_at=141)
            earlier = (replace(first, approval=short, approval_id=digest(short.raw)),)
            self.assertEqual(fx.scope(earlier).proposal["expires_at"], 141)
            with self.assertRaisesRegex(ValueError, "verified history"):
                review.check_recovery(fx.scope(earlier), fx.grant(fx.decision(earlier, expires_at=142)))

    def test_final_coverage_reserves_every_interruption_in_the_approved_trail(self):
        with Fixture("installed", "crates_io") as fx:
            first = fx.interrupted([fx.record(i, started=130, completed=131) for i in (0, 2, 4)],
                                   [1, 3, 5])
            second = fx.interrupted([fx.record(i, run=321, started=133, completed=134) for i in (1, 5)],
                                    [3], history=(first,), run=321, issued_at=132)
            history = (first, second)
            scope = fx.scope(history)
            decision = fx.grant(fx.decision(history))
            self.assertNotIn("trail", decision)

            def finish(checked, **changes):
                records = first.records + second.records + (fx.record(3, run=456, **changes),)
                return review.verify_set(fx.plan, decision, records, fx.observer, fx.verify, 140, [],
                                         scope=checked, complete=True)

            self.assertEqual(finish(scope), [])
            for stopped in first.unmeasured + second.unmeasured:
                for field in ("job", "runner"):
                    with self.subTest(field=field, reserved=stopped[field]), self.assertRaisesRegex(
                            ValueError, "duplicate"):
                        finish(scope, **{field: stopped[field]})
            for trail in ((), scope.trail[1:], scope.trail[::-1],
                          (dict(scope.trail[0], unmeasured=[]), scope.trail[1])):
                with self.assertRaisesRegex(ValueError, "verified history"):
                    finish(replace(scope, trail=trail))

    def test_unstarted_job_has_no_runner_to_reserve(self):
        with Fixture("pair_replay", "prebuilt") as fx:
            prior = fx.interrupted([fx.record(i, started=131, completed=134) for i in (0, 2)], [1])
            cell = dict(target=TARGETS[1], mode="replay")
            history = (replace(prior, unmeasured=(dict(cell, reason="not_started"),)),)
            decision = fx.grant(fx.decision(history))
            scope = fx.scope(history)
            self.assertEqual(review.verify_set(fx.plan, decision, prior.records, fx.observer,
                                               fx.verify, 140, [], scope=scope), [cell])
            fresh = fx.record(1, run=456)
            self.assertEqual(review.verify_set(fx.plan, decision, prior.records + (fresh,), fx.observer,
                                               fx.verify, 140, [], scope=scope, complete=True), [])

    def test_fresh_hosts_and_offline_only_recovery(self):
        with Fixture("installed", "prebuilt") as fx:
            all_records = [fx.record(i, started=131, completed=134) for i in range(6)]
            prior = all_records[:1] + all_records[2:]
            history = (fx.interrupted(prior, [1]),)
            decision = fx.grant(fx.decision(history))
            scope = fx.scope(history)
            events = []
            def check(records, *, complete=False, validator=fx.verify):
                return review.verify_set(fx.plan, decision, records, fx.observer, validator, 140, events,
                                         scope=scope, complete=complete)
            self.assertEqual(check(prior), [dict(target=TARGETS[0], mode="fresh_offline")])
            self.assertEqual(check(prior + [fx.record(1, run=456)], complete=True), [])
            stopped, = history[0].unmeasured
            for field in ("job", "runner"):
                with self.subTest(reused=field):
                    reused = fx.record(1, run=456, **{field: stopped[field]})
                    with self.assertRaisesRegex(ValueError, "duplicate"):
                        check(prior + [reused], complete=True)
                    self.assertEqual(events[-1]["outcome"], "duplicate")
            with self.assertRaisesRegex(ValueError, "incomplete"):
                check(prior, complete=True)
            with self.assertRaisesRegex(ValueError, "duplicate"):
                check(prior + prior[:1])
            self.assertEqual(events[-1]["outcome"], "duplicate")
            with self.assertRaises(ValueError):
                fx.grant(fx.decision(history, combine=False))
            for change in (dict(runner="host-0"), dict(fresh=1), dict(run=True), dict(job=200),
                           dict(run=123), dict(attempt=2), dict(phase="pair_initial"), dict(route="crates_io"),
                           dict(started=132), dict(outcome="failed"), dict(build_id=digest(b"rebuild")),
                           dict(package_id=digest(b"different")), dict(plan_id=digest(b"different"))):
                with self.subTest(change=change), self.assertRaises(ValueError):
                    check(prior + [fx.record(1, **(dict(run=456) | change))], complete=True)
            with self.assertRaises(ValueError):
                check([(prior[0][0], b"changed")])
            with self.assertRaises(ValueError):
                check(prior, validator=lambda *_: False)


if __name__ == "__main__":
    unittest.main()
