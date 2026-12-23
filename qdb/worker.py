"""One replay or search with a fresh proof directory and no received source text."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.


def replay(result, prior):
    require(type(prior) is dict and prior.keys() == {"draft_version", "tool", "outcome", "result"}
            and prior["tool"] == "qdb" and type(prior["draft_version"]) is int
            and prior["draft_version"] == 1, "stale_trace")
    stored = prior.get("result")
    require(type(stored) is dict and stored.get("mode") in ("live", "direct", "enumerate", "replay"),
            "stale_trace")
    status = stored.get("status")
    require(status in ("proved", "counterexample", "inconclusive")
            and prior["outcome"] == ("failed" if status == "inconclusive" else "ok")
            and (status == "proved") == (stored.get("reason") == "kernel_checked")
            and (status == "proved") == ("axioms" in stored)
            and (status == "counterexample") == ("witness" in stored), "stale_trace")
    for field in ("obligation", "obligation_sha256", "environment", "worker_sha256"):
        require(canonical(stored.get(field)) == canonical(result[field]), "stale_trace")
    require("evidence" in stored and type(stored["evidence"]) is dict, "stale_trace")
    if stored["mode"] == "live":
        require("selection" in stored["evidence"], "stale_trace")
    if stored["mode"] == "direct":
        require(stored["evidence"].get("proposal") == simple("unitary_equiv"), "stale_trace")
    if stored["mode"] in ("direct", "enumerate"):
        require("selection" not in stored["evidence"], "stale_trace")
    return stored["evidence"]


def execute(job):
    start = time.monotonic()
    goal, mode = job["obligation"], job["mode"]
    stats = dict(work=0, work_limit=MAX_WORK, candidates=0, applications=0, reuse=0,
                 lemmas=0, replay_nodes=goal["nodes"], replay_limit=8192, simplifier_limit=4096)
    result = dict(obligation=goal, obligation_sha256=job["obligation_sha256"], mode=mode,
                  status="inconclusive", stats=stats, worker_sha256=job["worker_sha256"])
    stage = "environment"
    try:
        require(digest(canonical(goal)) == job["obligation_sha256"], "stale_goal")
        require(goal["nodes"] <= 8192, "work_limit")
        root = Path(job["qptl"])
        inventory_now, lean, path = inventory(root, Path(job["native"]), goal["subject"]["compiler_release"])
        require(inventory_now == job["pin"], "environment_unavailable")
        result["environment"] = inventory_now
        stats["setup_ms"] = int((time.monotonic()-start)*1000)
        stored = replay(result, job["replay"]) if mode == "replay" else None
        stage = "proposal"
        stats["candidates"] = 1
        rows = goal["matrix_product"]
        selected = mode == "live" or (stored is not None and "selection" in stored)
        if selected:
            if mode == "live":
                result["api"] = {}
                with tempfile.TemporaryDirectory() as tmp:
                    selection = invoke(goal, job["codex"], result["api"], Path(tmp), stats)
            else:
                selection = stored["selection"]
            plan = expand_selection(len(rows), selection)
        elif stored is not None:
            plan = stored.get("proposal")
        elif mode == "enumerate":
            stats["candidates"] = 0
            plan = enumerate_plans(rows, stats)
        else:
            require(mode == "direct")
            plan = simple("unitary_equiv")
        # No invalid response text can reach the log, Lean or a shell.
        source = None if plan == simple("abstain") else render(goal, plan, stats)
        if source is None:
            decode(rows, plan, stats)
        evidence = dict(proposal=plan, lean_sha256=digest(source) if source else None,
                        proposition_sha256=job["obligation_sha256"])
        if selected:
            evidence["selection"] = selection
        require(stored is None or canonical(stored) == canonical(evidence), "stale_trace")
        result["evidence"] = evidence
        require(source is not None, "abstained")
        stage = "proof"
        proof_start = time.monotonic()
        with tempfile.TemporaryDirectory() as tmp:
            result["axioms"] = verify(lean, path, source, Path(tmp))
        result.update(status="proved", reason="kernel_checked")
    except Refusal as failure:
        result["reason"] = str(failure)
    except subprocess.TimeoutExpired:
        result["reason"] = stage + "_timeout"
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError,
            AttributeError, RecursionError, OverflowError):
        result["reason"] = dict(environment="environment_unavailable", proposal="invalid_proposal",
                                proof="checker_unavailable")[stage]
    if stage == "proof":
        stats["proof_ms"] = int((time.monotonic()-proof_start)*1000)
    if stage != "environment" and result["reason"] != "stale_trace":
        witness = difference(goal)
        if witness:
            result.update(status="counterexample", witness=witness)
    stats["elapsed_ms"] = int((time.monotonic()-start)*1000)
    return result


if __name__ == "__main__":
    print(canonical(execute(json.load(sys.stdin))), end="")
