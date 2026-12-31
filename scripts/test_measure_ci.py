"""Measured queue/runner accounting must not become an invented benchmark."""

import copy
import json
import sys
import os
from pathlib import Path
import tempfile
from unittest.mock import patch
import unittest

sys.dont_write_bytecode = True
from measure_ci import SMOKE_JOBS, summarize
import ci_experiment_host as host
import shadow_maintained_support as support
import check_shadow_orders as orders


class ShadowOrders(unittest.TestCase):
    def setUp(self):
        self.context = dict(run_id="23", attempt="1", head="a"*40, ids=["one", "two"],
                            manifest="b"*64, dependencies="primed",
                            selection=dict(case="source-proof", head="a"*40, base="c"*40))

    def example(self, first):
        common = dict(run_id="23", attempt="1", first=first, status="matched")
        driver = dict(common, arms={}, format="qleisli.native-driver-shadow", version=2, case_profile="small-qubit",
                      workers=4, mismatches=[], expected_ids=["one", "two"], binding=dict(head="a"*40),
                      manifest_sha256="b"*64)
        audit = dict(common, arms={}, format="qleisli.support-smoke-shadow", version=1,
                     selection=self.context["selection"].copy(), dependencies="primed",
                     registry=dict(state="primed", files=47, sha256="1"*64))
        for mode in sorted(orders.MODES, key=lambda x: x != first):
            driver["arms"][mode] = dict(status="executed", elapsed_seconds=2,
                                        rust_dependency_targets=1 if mode == "shared" else 6,
                                        observations_sha256=dict(one="d"*64, two="e"*64),
                                        oracle_comparisons=dict(one=1, two=2))
            audit["arms"][mode] = dict(status="checked", exit_code=0, profile="release",
                                       opt_level="0" if mode == "shared" else "default",
                                       observation_sha256="f"*64, seconds=3)
        return driver, audit

    def test_distinct_times_are_retained_in_both_orders(self):
        for first, second in (orders.MODES, orders.MODES[::-1]):
            a, b = self.example(first), self.example(second)
            b[0]["arms"][first]["elapsed_seconds"] = 7.5
            observed = orders.compare([a, b], first, self.context)
            self.assertEqual(list(observed["orders"]), [first, second])
            self.assertEqual(observed["orders"][second][first]["driver_seconds"], 7.5)
            self.assertEqual(observed["orders"][first][first]["driver_seconds"], 2)

    def test_missing_reused_or_inconsistent_orders_fail(self):
        a = self.example("standalone")
        for bad in ([a], [a, a], [a, a, a]):
            with self.assertRaises(ValueError):
                orders.compare(bad, "standalone", self.context)
        mutations = [
            (0, "run_id", "42"), (1, "attempt", "2"), (0, "status", "failed"),
            (0, "case_profile", "manifest"), (0, "format", "qleisli.native-driver-coverage"),
            (1, "first", "standalone"), (0, "workers", 3), (0, "binding.head", "f"*40),
            (1, "registry.files", 0), (1, "registry.sha256", "2"*64),
            (0, "manifest_sha256", "2"*64), (0, "expected_ids", ["one"]),
            (1, "selection.case", "descriptive"), (1, "arms.standalone.exit_code", 1),
            (1, "arms.shared.seconds", float("nan")), (0, "arms.shared.elapsed_seconds", -1),
            (0, "arms.shared.oracle_comparisons.two", 3), (1, "arms.shared.opt_level", "default"),
            (0, "arms.standalone.observations_sha256.one", "5"*64)]
        for index, field, value in mutations:
            b = self.example("shared")
            edited = b[index]
            *parents, leaf = field.split(".")
            for part in parents:
                edited = edited[part]
            edited[leaf] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                orders.compare([a, b], "standalone", self.context)
        b = self.example("shared")
        for row in b[1]["arms"].values():
            row["observation_sha256"] = "7"*64
        with self.assertRaisesRegex(ValueError, "orders disagree"):
            orders.compare([a, b], "standalone", self.context)


class Measurements(unittest.TestCase):
    facts = dict(image_version="20261218.1.0", architecture="x86_64", cpu_model="Example CPU @ 2.60GHz",
                 logical_cpus=4, memory_limit_bytes=4 * 1024**3)

    def setUp(self):
        self.run = dict(id=1, html_url="https://example.invalid/run", status="completed", event="pull_request",
                        head_sha="a" * 40, conclusion="success", created_at="2026-10-02T00:00:00Z")
        self.jobs = {"jobs": [
            dict(name="code", status="completed", conclusion="success", started_at="2026-10-02T00:00:10Z", completed_at="2026-10-02T00:01:10Z"),
            dict(name="proof", status="completed", conclusion="success", started_at="2026-10-02T00:00:20Z", completed_at="2026-10-02T00:02:20Z"),
        ]}

    def test_parallel_jobs_separate_queue_latency_and_runner_minutes(self):
        result = summarize(self.run, self.jobs)
        self.assertEqual(result["initial_queue_seconds"], 10)
        self.assertEqual(result["feedback_seconds"], 140)
        self.assertEqual(result["execution_elapsed_seconds"], 130)
        self.assertEqual(result["runner_minutes"], 3)
        self.assertEqual(result["cache_observation"], "unavailable")

    def test_skipped_and_cancelled_jobs_are_not_fabricated_successes(self):
        jobs = copy.deepcopy(self.jobs)
        jobs["jobs"] += [dict(name="skipped", status="completed", conclusion="skipped", started_at="2026-10-02T00:00:22Z", completed_at="2026-10-02T00:00:21Z")]
        result = summarize(self.run, jobs)
        self.assertEqual(result["jobs"][-1]["conclusion"], "skipped")
        self.assertEqual(result["jobs"][-1]["runner_seconds"], 0)
        self.assertEqual(result["runner_minutes"], 3)
        jobs["jobs"][0]["conclusion"] = "cancelled"
        self.assertEqual(summarize(self.run, jobs)["jobs"][0]["conclusion"], "cancelled")
        self.run["status"] = "in_progress"
        with self.assertRaises(ValueError):
            summarize(self.run, jobs)

    def test_pr_head_and_checked_merge_sha_are_distinct(self):
        report = dict(head="b" * 40, needs={
            "changes": {"outputs": {"profile": "full"}},
            "check-rust": {"outputs": {"dependency-cache": "true"}},
        })
        result = summarize(self.run, self.jobs, report)
        self.assertEqual(result["head_sha"], "a" * 40)
        self.assertEqual(result["validated_sha"], "b" * 40)
        self.assertEqual(result["dependency_cache"]["check-rust"], "true")
        self.assertEqual(result["proof_lane"], "unavailable")
        report["needs"]["changes"]["outputs"]["proof_lane"] = "tests"
        self.assertEqual(summarize(self.run, self.jobs, report)["proof_lane"], "tests")

    def test_reruns_do_not_count_the_previous_attempt_or_manual_wait_as_queue(self):
        self.run["run_attempt"] = 2
        self.run["created_at"] = "2026-10-01T23:00:00Z"
        self.run["run_started_at"] = "2026-10-02T00:00:00Z"
        self.assertEqual(summarize(self.run, self.jobs)["initial_queue_seconds"], 10)
        self.assertEqual(summarize(self.run, self.jobs)["feedback_seconds"], 140)

    def test_partial_jobs_wrong_attempt_or_missing_times_cannot_reduce_runner_cost(self):
        for field, value in [('started_at', None), ('completed_at', None), ('run_id', 2), ('run_attempt', 3)]:
            jobs = copy.deepcopy(self.jobs)
            jobs['jobs'][1][field] = value
            with self.subTest(field), self.assertRaises(ValueError):
                summarize(self.run, jobs)
        with self.assertRaisesRegex(ValueError, 'truncated'):
            summarize(self.run, self.jobs | {'total_count': 3})

    def test_smoke_needs_complete_success_and_separates_observed_phases(self):
        run = self.run | dict(path='.github/workflows/ci.yml')
        rows = [self.jobs['jobs'][0] | dict(name=name, run_id=1, run_attempt=1) for name in sorted(SMOKE_JOBS)]
        rows[0].update(created_at='2026-10-02T00:00:04Z',
                       steps=[dict(name='Run ./.github/actions/native-runtime', conclusion='success',
                                   started_at='2026-10-02T00:00:12Z', completed_at='2026-10-02T00:00:44Z')])
        jobs = dict(total_count=len(rows), jobs=rows)
        first = summarize(run, jobs, smoke=True)['jobs'][0]
        self.assertEqual(first['job_queue_seconds'], 6)
        self.assertEqual(first['start_offset_seconds'], 10)
        self.assertEqual(first['observed_step_seconds'], {'native-build-and-audit': 32})
        for mutation in ('duplicate', 'missing', 'failed'):
            changed = copy.deepcopy(jobs)
            if mutation == 'duplicate':
                changed['jobs'][0]['name'] = changed['jobs'][1]['name']
            elif mutation == 'missing':
                changed['jobs'].pop()
                changed['total_count'] -= 1
            else:
                changed['jobs'][0]['conclusion'] = 'failure'
            with self.subTest(mutation), self.assertRaises(ValueError):
                summarize(run, changed, smoke=True)
        rows[0].pop("run_id")
        with self.assertRaises(ValueError):
            summarize(run, jobs, smoke=True)

    def test_smoke_rejects_omitted_audit_even_when_total_count_matches(self):
        run = self.run | dict(path=".github/workflows/ci.yml")
        rows = [self.jobs["jobs"][0] | dict(name=name, run_id=1, run_attempt=1)
                for name in sorted(SMOKE_JOBS)]
        self.assertIn("check-source-audit", {row["name"] for row in rows})
        for absent in sorted(SMOKE_JOBS):
            partial = [row for row in rows if row["name"] != absent]
            with self.subTest(missing=absent), self.assertRaises(ValueError):
                summarize(run, dict(total_count=len(partial), jobs=partial), smoke=True)

    def test_same_commit_smoke_comparisons_cannot_swap_attempts(self):
        branch = "codex/ci-shadow-case"
        run = self.run | dict(event="workflow_dispatch", path=".github/workflows/ci.yml", head_branch=branch,
                              repository=dict(full_name="MGYamada/Qleisli"), run_attempt=1)
        rows = [self.jobs["jobs"][0] | dict(name=name, run_id=1, run_attempt=1, labels=["ubuntu-24.04"])
                for name in SMOKE_JOBS]
        jobs = dict(total_count=len(rows), jobs=rows)
        source = dict(event=run["event"], profile="smoke", proof_lane="source-and-qptl",
                      head=run["head_sha"], support_profile="baseline", ref="refs/heads/" + branch,
                      run_id="1", attempt="1")
        receipt = host.identity("baseline", run["head_sha"], "1", "1") | dict(host=self.facts)
        result = summarize(run, jobs, source, smoke=True, comparison_host=receipt)
        self.assertEqual(result["support_profile"], "baseline")
        self.assertEqual(result["comparison_host"], self.facts)
        for mutation in (dict(run_id="2"), dict(attempt="2"), dict(ref="refs/heads/main"),
                         dict(support_profile="unknown"), dict(head="b" * 40)):
            with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                summarize(run, jobs, source | mutation, smoke=True, comparison_host=receipt)
        for mutation in (None, dict(profile="opt0"), dict(job="shadow"), dict(attempt="2"),
                         dict(run_id="2"), dict(head="0" * 40), dict(version=True), dict(extra="unknown"),
                         dict(host=self.facts | dict(machine_name="private")),
                         dict(host=self.facts | dict(logical_cpus=True)),
                         dict(host=self.facts | dict(memory_limit_bytes=0)),
                         dict(host=self.facts | dict(image_version="missing"))):
            with self.subTest(host=mutation), self.assertRaises(ValueError):
                summarize(run, jobs, source, smoke=True,
                          comparison_host=None if mutation is None else receipt | mutation)

    def test_registry_contents_and_change_must_match_this_exact_smoke_arm(self):
        import ci_support_registry as registry
        branch = "codex/ci-shadow-compare"
        run = self.run | dict(event="workflow_dispatch", path=".github/workflows/ci.yml", head_branch=branch,
                              repository=dict(full_name="MGYamada/Qleisli"), run_attempt=1)
        rows = [self.jobs["jobs"][0] | dict(name=name, run_id=1, run_attempt=1, labels=["ubuntu-24.04"])
                for name in SMOKE_JOBS]
        setup = dict(name="Prepare and record isolated support dependencies", conclusion="success",
                     started_at=rows[0]["started_at"], completed_at=rows[0]["completed_at"])
        next(r for r in rows if r["name"] == "check-qleisli")["steps"] = [setup]
        jobs = dict(total_count=len(rows), jobs=rows)
        diff = dict(base="b"*40, head=run["head_sha"], case="source-proof", paths=["a.lean"], diff_profile="full")
        source = dict(event=run["event"], profile="smoke", proof_lane="source-and-qptl",
                      head=run["head_sha"], support_profile="opt0", ref="refs/heads/" + branch,
                      run_id="1", attempt="1", support_change=diff, support_registry="primed")
        context = host.identity("opt0", run["head_sha"], "1", "1")
        facts = context | dict(host=self.facts)
        selection = dict(state="primed", base=diff["base"], case=diff["case"])
        files = {"registry/cache/index.crates.io-abc/a-1.0.0.crate": "a"*64,
                 "registry/index/index.crates.io-abc/config.json": "c"*64}
        original = registry.describe(context, selection, files)

        def read(record, **changed):
            return summarize(run, jobs, source | changed, smoke=True, comparison_host=facts, support_registry=record)

        self.assertEqual(read(original)["support_registry"]["archive_count"], 1)
        cold = registry.describe(context, selection | dict(state="cold"), {})
        self.assertEqual(read(cold, support_registry="cold")["support_registry"]["files"], 0)
        for bad in (None, cold, original | dict(files={}), original | dict(archive_count=True),
                    original | dict(context=context | dict(attempt="2")), original | dict(sha256="f"*64)):
            with self.subTest(bad), self.assertRaises(ValueError):
                read(bad)
        with self.assertRaises(ValueError):
            read(original, support_change=diff | dict(base="c"*40))
        with self.assertRaises(ValueError):
            registry.describe(context, selection, files | {"credentials.toml": "0"*64})
        with self.assertRaises(ValueError):
            registry.describe(context, selection | dict(state="cold"), files)
        setup["conclusion"] = "skipped"
        with self.assertRaises(ValueError):
            read(original)

    def test_host_receipt_binds_the_actual_shadow_job_and_only_reviewed_machine_facts(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "proc").mkdir()
            (root / "proc/cpuinfo").write_text("model name\t: Example CPU @ 2.60GHz\nserial: excluded\n")
            (root / "proc/meminfo").write_text("MemTotal:        8388608 kB\n")
            limit = root / "sys/fs/cgroup/memory.max"
            limit.parent.mkdir(parents=True)
            limit.write_text(str(4 * 1024**3))
            env = dict(RUNNER_TEMP=tmp, ImageVersion=self.facts["image_version"], GITHUB_JOB="shadow",
                       GITHUB_EVENT_NAME="workflow_dispatch", GITHUB_REPOSITORY="MGYamada/Qleisli",
                       GITHUB_SHA=self.run["head_sha"], GITHUB_RUN_ID="1", GITHUB_RUN_ATTEMPT="1",
                       OTHER_DETAIL="excluded")
            with (patch("platform.machine", return_value="x86_64"),
                  patch("os.sched_getaffinity", create=True, return_value=set(range(4)))):
                facts = host.host(env, root)
                self.assertEqual(facts, self.facts)
                limit.write_text("max")
                self.assertEqual(host.host(env, root)["memory_limit_bytes"], 8 * 1024**3)
            with patch.object(host, "host", return_value=facts):
                host.write(env, "drivers")
                with self.assertRaises(FileExistsError):
                    host.write(env, "drivers")
            record = json.loads((root / "comparison-host.json").read_text())
            self.assertNotIn("excluded", json.dumps(record))
            run = self.run | dict(event="workflow_dispatch", path=".github/workflows/native-driver-shadow.yml",
                                  run_attempt=1, repository=dict(full_name="MGYamada/Qleisli"))
            row = self.jobs["jobs"][0] | dict(name="shadow", run_id=1, run_attempt=1, labels=["ubuntu-24.04"])
            self.assertEqual(summarize(run, {"jobs": [row]}, comparison_host=record)["comparison_host"], facts)
            for mutation in (dict(name="other"), dict(labels=["self-hosted"])):
                with self.subTest(mutation=mutation), self.assertRaises(ValueError):
                    summarize(run, {"jobs": [row | mutation]}, comparison_host=record)

    def test_shadow_requires_representative_impact_and_bound_ancestor(self):
        head, base = 'a' * 40, 'b' * 40
        with (patch.dict(os.environ, GITHUB_SHA=head),
              patch.object(support, 'clean_candidate', return_value={'commit': head}),
              patch.object(support.subprocess, 'run') as git,
              patch.object(support.ci_profiles, 'plan') as plan):
            plan.return_value = dict(paths=['CHANGELOG.md'], profile='docs', proof_lane='tests')
            self.assertEqual(support.selection(Path.cwd(), head, base, 'descriptive')['base'], base)
            self.assertIn('--is-ancestor', git.call_args.args[0])
            with self.assertRaisesRegex(ValueError, 'source or proof'):
                support.selection(Path.cwd(), head, base, 'source-proof')
            plan.return_value = dict(paths=['lean-kernel/Main.lean'], profile='full', proof_lane='tests')
            self.assertEqual(support.selection(Path.cwd(), head, base, 'source-proof')['head'], head)
            for case in ('descriptive', 'unknown'):
                with self.assertRaises(ValueError):
                    support.selection(Path.cwd(), head, base, case)
            with self.assertRaises(ValueError):
                support.selection(Path.cwd(), head, head, 'manual-kernel')

    def test_shadow_clones_only_matching_cargo_index_and_archive_inputs(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            for name in ('registry/index/pkg', 'registry/cache/pkg.crate', 'registry/src/pkg', 'target/debug/bin'):
                path = root / name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(name.encode())
            homes = [root / 'left', root / 'right']
            self.assertEqual(support.registry(root, homes, 'primed')['files'], 2)
            for home in homes:
                self.assertFalse((home / 'target').exists())
                self.assertFalse((home / 'registry/src').exists())
            self.assertEqual(support.registry(root, [root / 'a', root / 'b'], 'cold')['files'], 0)

    def test_step_timings_retain_missing_and_skipped_observations(self):
        steps = [dict(name="build", conclusion="success", started_at="2026-10-02T00:00:10Z", completed_at="2026-10-02T00:00:40Z"),
                 dict(name="audit", conclusion="skipped"), dict(name="unknown", conclusion="cancelled")]
        self.jobs["jobs"][0]["steps"] = steps
        observed = summarize(self.run, self.jobs)["jobs"][0]["steps"]
        self.assertEqual([step["seconds"] for step in observed], [30, 0, None])
        steps[0]["completed_at"] = "2026-10-02T00:00:00Z"
        with self.assertRaises(ValueError):
            summarize(self.run, self.jobs)


if __name__ == "__main__":
    unittest.main()
