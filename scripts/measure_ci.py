#!/usr/bin/env python3
"""Summarize GitHub run/jobs API snapshots without guessing cache or queue data.

Runner minutes are summed job wall time, not GitHub billing (OS multipliers and
rounding differ). Initial queue and feedback elapsed time are reported separately.
Only observed dependency-cache outputs may be labelled hits; Lean project build
caches are disabled; proof replay is recorded separately from routine tests.
"""

import argparse
from datetime import datetime
import json
from pathlib import Path
import sys

from ci_support_profile import EXPERIMENT_BRANCH


def timestamp(value: str) -> datetime:
    return datetime.fromisoformat(value.replace("Z", "+00:00"))


SMOKE_JOBS = {
    "distribution", "rust", "rust-msrv", "macos-source", "interop", "lean",
    "lean-kernel", "docs", "check-qleisli", "check-source-audit",
}


def phase(name):
    """Use published step boundaries. Never split a mixed step by estimation."""
    if name.startswith(("Set up job", "Run actions/checkout@", "Run ./.github/actions/rust-toolchain",
                        "Run leanprover/lean-action@", "Run julia-actions/setup-julia@",
                        "Run ./.github/actions/install-mdbook", "Instantiate the isolated Julia")):
        return "setup"
    if name == "Run ./.github/actions/pinned-gmp":
        return "gmp-build-and-test"
    if name == "Run ./.github/actions/native-runtime":
        return "native-build-and-audit"
    if name == "Compare original manifest inputs for coverage only":
        return "manifest-coverage"
    if name.startswith("Compile and audit the Lean library"):
        return "lean-compile-and-audit"
    if name == "Prepare and record isolated support dependencies":
        return "support-registry-setup"
    if name == "Audit maintained source with the verified support package":
        return "support-build-and-audit"
    if name.startswith(("Run the native scalar", "Run cargo ", "Run python3 scripts/run_selected_tests.py",
                        "Build QPTL proofs", "Check phase execution", "Cross-check the wide codec")):
        return "build-and-test"
    if name.startswith(("Retain ", "Post Run ", "Complete job")):
        return "retention-and-cleanup"
    return "other"


def summarize(run: dict, jobs: dict, validation: dict | None = None, *, smoke=False, comparison_host=None,
              support_registry=None) -> dict:
    if run["status"] != "completed" or not isinstance(jobs.get("jobs"), list):
        raise ValueError("only complete observed runs can be measured")
    entries = jobs["jobs"]
    if "total_count" in jobs and jobs["total_count"] != len(entries):
        raise ValueError("truncated job snapshot")
    if any(job.get("run_id", run["id"]) != run["id"]
           or job.get("run_attempt", run.get("run_attempt", 1)) != run.get("run_attempt", 1)
           for job in entries):
        raise ValueError("jobs belong to a different run or attempt")
    if any(not (job.get("started_at") and job.get("completed_at")) for job in entries
           if job.get("conclusion") != "skipped"):
        raise ValueError("missing active job timestamps")
    if smoke:
        names = [job["name"] for job in entries]
        if (run.get("path") != ".github/workflows/ci.yml" or run.get("conclusion") != "success"
                or jobs.get("total_count") != len(entries) or len(set(names)) != len(entries)
                or any(job.get("run_id") != run["id"] or job.get("run_attempt") != run.get("run_attempt", 1)
                       for job in entries)
                or not SMOKE_JOBS <= set(names)
                or any(job.get("conclusion") != "success" for job in entries if job["name"] != "deploy-pages")):
            raise ValueError("expected a complete successful hosted smoke workflow")
    active = [job for job in jobs["jobs"] if job.get("conclusion") != "skipped" and job.get("started_at") and job.get("completed_at")]
    if not active or any(job.get("status") != "completed" for job in jobs["jobs"]):
        raise ValueError("incomplete job snapshot")
    # All-skipped jobs can have equal timestamps; retain them but charge zero time.
    first = min(timestamp(job["started_at"]) for job in active)
    last = max(timestamp(job["completed_at"]) for job in active)
    reference = run["created_at"] if run.get("run_attempt", 1) == 1 else run["run_started_at"]
    created = timestamp(reference)
    duration = sum((timestamp(job["completed_at"]) - timestamp(job["started_at"])).total_seconds() for job in active)
    result = dict(
        run_id=run["id"], attempt=run.get("run_attempt", 1), url=run["html_url"],
        event=run["event"], head_sha=run["head_sha"], conclusion=run["conclusion"],
        queue_reference=reference,
        initial_queue_seconds=(first - created).total_seconds(),
        feedback_seconds=(last - created).total_seconds(),
        execution_elapsed_seconds=(last - first).total_seconds(),
        runner_seconds=duration, runner_minutes=round(duration / 60, 3),
        cache_observation="unavailable", jobs=[],
    )
    for job in jobs["jobs"]:
        seconds = None
        if job["conclusion"] == "skipped":
            seconds = 0
        elif job.get("started_at") and job.get("completed_at"):
            seconds = (timestamp(job["completed_at"]) - timestamp(job["started_at"])).total_seconds()
            if seconds < 0:
                raise ValueError("inconsistent job timestamps")
        steps = []
        phases = {}
        for step in job.get("steps", []):
            elapsed = None
            if step.get("conclusion") == "skipped":
                elapsed = 0
            elif step.get("started_at") and step.get("completed_at"):
                elapsed = (timestamp(step["completed_at"]) - timestamp(step["started_at"])).total_seconds()
                if elapsed < 0:
                    raise ValueError("inconsistent step timestamps")
            bucket = phase(step["name"])
            if elapsed is not None:
                phases[bucket] = phases.get(bucket, 0) + elapsed
            steps.append(dict(name=step["name"], conclusion=step.get("conclusion"), seconds=elapsed,
                              phase=bucket))
        start = None if job["conclusion"] == "skipped" else timestamp(job["started_at"])
        offset = (start - created).total_seconds() if start is not None else None
        queue = None
        if start is not None and job.get("created_at"):
            queue = (start - timestamp(job["created_at"])).total_seconds()
            if queue < 0:
                raise ValueError("inconsistent job queue timestamps")
        result["jobs"].append(dict(name=job["name"], conclusion=job["conclusion"], runner_seconds=seconds,
                                   start_offset_seconds=offset, job_queue_seconds=queue,
                                   observed_step_seconds=phases, steps=steps))
    if smoke:
        result["profile"] = "smoke"
        if validation is not None:
            profile = validation.get("support_profile", "unavailable")
            if profile not in ("normal", "unavailable"):
                ref = validation.get("ref", "")
                if (profile not in ("baseline", "opt0") or run["event"] != "workflow_dispatch"
                        or not EXPERIMENT_BRANCH.fullmatch(ref) or ref != "refs/heads/" + run["head_branch"]
                        or validation.get("run_id") != str(run["id"])
                        or validation.get("attempt") != str(run["run_attempt"])):
                    raise ValueError("support comparison selection is not bound to this attempt")
            if (validation.get("profile") != "smoke" or validation.get("event") != run["event"]
                    or validation.get("proof_lane") != "source-and-qptl"
                    or (run["event"] != "pull_request" and validation.get("head") != run["head_sha"])):
                raise ValueError("smoke selection is not bound to this run")
            result.update(validated_sha=validation["head"], base=validation.get("base"),
                          proof_lane=validation["proof_lane"],
                          support_profile=profile)
    elif validation:
        # PR run.head_sha is the author branch, while jobs validate GitHub's merge
        # commit. Retain both identities rather than claiming they are identical.
        needs = validation["needs"]
        outputs = needs["changes"]["outputs"]
        if outputs.get("head", validation["head"]) != validation["head"] or (
            run["event"] != "pull_request" and run["head_sha"] != validation["head"]
        ):
            raise ValueError("validation artifact is not bound to the observed run")
        result["validated_sha"] = validation["head"]
        result["profile"] = outputs["profile"]
        result["proof_lane"] = outputs.get("proof_lane", "unavailable")
        result["dependency_cache"] = {
            name: item.get("outputs", {}).get("dependency-cache", "unavailable")
            for name, item in needs.items() if name.startswith("check-") and name != "check-docs"
        }
        result["cache_observation"] = "observed required-check outputs; project build cache disabled"
    experiment = ("drivers" if run.get("path") == ".github/workflows/native-driver-shadow.yml"
                  else result.get("support_profile"))
    if comparison_host is not None or experiment in ("drivers", "baseline", "opt0"):
        import ci_experiment_host
        result["comparison_host"] = ci_experiment_host.verify(comparison_host, run, entries, experiment)
    setup = [step for job in entries if job["name"] == "check-qleisli" for step in job.get("steps", [])
             if phase(step["name"]) == "support-registry-setup" and step.get("conclusion") != "skipped"]
    if setup or support_registry is not None or {"support_registry", "support_change"}.intersection(validation or {}):
        from ci_support_registry import verify
        if (not smoke or validation is None or experiment not in ("baseline", "opt0")
                or not isinstance(support_registry, dict) or len(setup) != 1
                or setup[0].get("conclusion") != "success"):
            raise ValueError("isolated support setup needs a complete smoke selection and registry record")
        result["support_registry"] = verify(support_registry, run, validation)
        result["cache_observation"] = "support registry only, other cache states unobserved"
    if any(value < 0 for value in [result["initial_queue_seconds"], result["feedback_seconds"], duration]):
        raise ValueError("inconsistent timestamps")
    return result


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("run", type=Path)
    parser.add_argument("jobs", type=Path)
    parser.add_argument("--validation", type=Path, help="validation artifact or ci-selection.json for --smoke")
    parser.add_argument("--smoke", action="store_true", help="require all current hosted checks to have passed")
    parser.add_argument("--comparison-host", type=Path, help="comparison-host.json for an experimental dispatch")
    parser.add_argument("--support-registry", type=Path, help="support-registry.json for isolated dependencies")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        from check_ratification_packet import json_object
        host = json_object(args.comparison_host.read_bytes(), "comparison host") if args.comparison_host else None
        registry = json_object(args.support_registry.read_bytes(), "support registry") if args.support_registry else None
        result = summarize(json.loads(args.run.read_text()), json.loads(args.jobs.read_text()),
                           json.loads(args.validation.read_text()) if args.validation else None, smoke=args.smoke,
                           comparison_host=host, support_registry=registry)
        text = json.dumps(result, indent=2) + "\n"
        if args.output:
            args.output.write_text(text)
        else:
            print(text, end="")
        return 0
    except (OSError, ValueError, KeyError, TypeError) as failure:
        print(f"CI measurement: {failure}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
