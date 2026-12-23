"""A single opt-in Codex launch. No chat login, tools, workspace or model fallback."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import signal
from collections import Counter

CODEX = "/opt/homebrew/bin/codex"
CODEX_SHA = "dff4bebb18d09865a49a8175b4872cbeebeef752e60cdce0d061fa94ad5ab7bf"
MODEL = "gpt-6-luna"
EFFORT = "high"
PROVIDER_TIMEOUT = 240


def schema(width):
    def record(**properties):
        return dict(type="object", properties=properties, required=list(properties),
                    additionalProperties=False)

    def array(value, length):
        return dict(type="array", items=value, maxItems=length)

    layer = dict(type="string", enum=["".join(p) for p in product("IHXZ", repeat=width)])
    margin = dict(type="integer", minimum=0, maximum=4)
    return record(action=dict(type="string", enum=["reduce", "unitary_equiv", "abstain"]),
                  prefix=margin, suffix=margin, rhs=array(layer, 4),
                  pairs=array(record(left=layer, right=layer), MAX_RULES))


def alignments(rows, stats):
    """Count syntactic pairs on every possible reflection axis, including
    the middle. Neither choose margins nor remove any candidate rhs.
    """
    profiles = []
    for shift in range(-4, 5):
        count = (len(rows)-abs(shift))//2
        if count < 1:
            continue
        charge(stats, 2*count)
        lo, hi = max(0, shift), len(rows)-1+min(0, shift)
        seen, unequal = set(), 0
        for i in range(count):
            a, b = rows[lo+i], rows[hi-i]
            seen.add((a, b))
            unequal += a != b
        profiles.append(dict(shift=shift, pairs=count, distinct=len(seen), unequal=unequal))
    return profiles


def prompt(goal, stats):
    rows = goal["matrix_product"]
    # Show the whole word at uniform offsets, with no chosen cut, algebraic
    # simplification, example solution, or feedback from another search.
    charge(stats, len(rows))
    blocks = [dict(offset=i, layers=" ".join(rows[i:i+16])) for i in range(0, len(rows), 16)]
    data = dict(basis=["Bit"]*goal["width"], target=goal["claim"]*goal["width"],
                assumptions=[], length=len(rows), frequencies=dict(Counter(rows)),
                alignments=alignments(rows, stats), product=blocks)
    return """Find a reusable local proof of the exact matrix equality below.
Use only the JSON schema. No tools or code. Each space-separated layer is a
tensor in low-to-high wire order. H, X, Z, I are Hadamard, Pauli X, Pauli Z,
identity. Concatenate the blocks in order. Offsets are zero-based. The array
is in matrix product order. Global phase matters.

Use reduce for long products. Direct unitary_equiv has only 4096 simplifier
steps. Do not count the full list by hand. Use the exact structural counts:
For each shift d, alignments counts ALL pairs W[i], W[j] with i < j and
i+j=N-1+d in the N layers. distinct counts different ordered pairs, unequal
counts positions with W[i]!=W[j]. These totals INCLUDE the middle.

Choose a shift with few distinct pairs. Leave prefix p and suffix s layers
untouched where p-s=d and p+s<=4. Choose a common rhs of k=1..4 layers.
Set n=(N-p-s-k)/2, a positive integer. Read rhs from W[p+n : p+n+k].
Require prefix * rhs * suffix to equal the target.
Propose each distinct (left,right)=(W[p+i],W[N-1-s-i]) for 0<=i<n once,
up to 16. Each pair asserts [left] ++ rhs ++ [right] = rhs. Combine signs
across wires. Use frequencies to cover all symbols outside rhs and margins.
The checker verifies all sites from i=n-1 to 0 and proves each lemma once.
For a small direct proof use unitary_equiv. If no plan works, abstain.
Both use prefix=suffix=0 and empty rhs and pairs. Never change the goal.
""" + canonical(data)


def expand_selection(length, selection):
    """Translate the model's margins and factored equalities into a shared plan.

    Only the length is available here. Never infer a missing pair, rhs or
    endpoint from the circuit. The common decoder checks every actual site.
    """
    require(type(selection) is dict and
            selection.keys() == {"action", "prefix", "suffix", "rhs", "pairs"})
    action = selection["action"]
    p, s = selection["prefix"], selection["suffix"]
    rhs, pairs = selection["rhs"], selection["pairs"]
    require(type(p) is int and type(s) is int and min(p, s) >= 0 and p+s <= 4, "invalid_cut")
    require(type(rhs) is list and type(pairs) is list)
    if action in ("unitary_equiv", "abstain"):
        require(p == s == 0 and not rhs and not pairs)
        return simple(action)
    require(action == "reduce" and 1 <= len(rhs) <= 4 and 1 <= len(pairs) <= MAX_RULES)
    count, odd = divmod(length-p-s-len(rhs), 2)
    require(count >= 1 and not odd, "invalid_cut")
    lemmas = []
    for pair in pairs:
        require(type(pair) is dict and pair.keys() == {"left", "right"})
        lemmas.append(dict(lhs=[pair["left"], *rhs, pair["right"]], rhs=rhs))
    return dict(action="reduce", start=p+count-1, count=count, lemmas=lemmas)


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs))
    return obj


def receipt(events, api):
    messages, usages, errors = [], [], []
    failed = False
    for item in events:
        if item.get("type") == "turn.completed":
            usages.append(item.get("usage"))
        elif item.get("type") in ("item.started", "item.completed"):
            body = item["item"]
            if body["type"] == "agent_message":
                if item["type"] == "item.completed":
                    messages.append(body["text"])
            else:
                require(body["type"] == "reasoning", "unapproved_item")
        elif item.get("type") in ("turn.failed", "error"):
            errors.append(str(item).lower())
            failed |= item["type"] == "turn.failed"
    if len(usages) == 1 and isinstance(usages[0], dict):
        inp, cache, out = (usages[0].get(k) for k in
                           ("input_tokens", "cached_input_tokens", "output_tokens"))
        if all(type(n) is int and 0 <= n < 10**9 for n in (inp, cache, out)) and cache <= inp:
            api.update(input_tokens=inp, cached_input_tokens=cache, output_tokens=out,
                       estimated_nanousd=100*(inp-cache)+10*cache+500*out)
    if failed or not messages:
        for reason, markers in [
            ("model_unavailable", ["model_not_found", "does not exist", "not supported", "no access"]),
            ("authentication", ["401", "403", "authentication", "incorrect api key"]),
            ("quota", ["429", "quota", "rate limit"]),
            ("transport", ["stream disconnected", "connection reset", "network error"])
        ]:
            require(not any(m in error for m in markers for error in errors), reason)
        raise Refusal("provider_failed")
    require(len(messages) == 1 and type(messages[0]) is str and len(messages[0]) <= 8192)
    require("input_tokens" in api, "usage_unavailable")
    return json.loads(messages[0], object_pairs_hook=unique)


def invoke(goal, codex, api, work, stats):
    require(codex == CODEX and checksum(Path(codex)) == CODEX_SHA, "provider_unavailable")
    text, contract = prompt(goal, stats), schema(goal["width"])
    api.update(model=MODEL, effort=EFFORT, timeout_seconds=PROVIDER_TIMEOUT, launches=0,
               request_count=None,
               cli_sha256=CODEX_SHA, estimated_nanousd=None, prompt_sha256=digest(text),
               schema_sha256=digest(canonical(contract)))
    directory = work/"empty"
    directory.mkdir()
    (work/"codex").mkdir()
    (work/"contract.json").write_text(canonical(contract))
    env = dict(PATH=SYSTEM, HOME=str(work), TMPDIR=str(work), LANG="en_US.UTF-8",
               CODEX_HOME=str(work/"codex"))
    cmd = [codex, "exec", "--ignore-user-config", "--ephemeral", "--skip-git-repo-check",
           "--sandbox", "read-only", "--no-subagents", "--json", "-m", MODEL,
           "-c", 'web_search="disabled"', "-c", f'model_reasoning_effort="{EFFORT}"',
           "-c", 'cli_auth_credentials_store="ephemeral"', "--output-schema", str(work/"contract.json")]
    for feature in ("hooks", "plugins", "apps", "shell_tool", "unified_exec", "computer_use"):
        cmd.extend(["--disable", feature])
    # Do not use a login token, inherited environment, shell substitution, argv or logs.
    # Only security needs the login home to select the user's Keychain.
    key = subprocess.run(["/usr/bin/security", "find-generic-password", "-s", "qleisli-qdb",
                          "-a", "qdb-dev-mac", "-w"], cwd=directory,
                         env=dict(PATH=SYSTEM, HOME=str(Path.home())),
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    secret = key.stdout.strip()
    require(not key.returncode and secret and all(32 < c < 127 for c in secret),
            "credential_unavailable")
    begin = time.monotonic()
    with tempfile.TemporaryFile(dir=work) as log:
        proc = subprocess.Popen([*cmd, "-"], cwd=directory,
                                env=dict(env, CODEX_API_KEY=secret.decode("ascii")),
                                stdin=subprocess.PIPE, stdout=log, stderr=subprocess.DEVNULL,
                                start_new_session=True)
        del key, secret
        api["launches"] = 1
        try:
            proc.communicate(text.encode(), timeout=PROVIDER_TIMEOUT)
        except subprocess.TimeoutExpired:
            os.killpg(proc.pid, signal.SIGKILL)
            proc.wait()
            raise Refusal("provider_timeout") from None
        finally:
            api["elapsed_ms"] = int((time.monotonic()-begin)*1000)
        require(log.tell() <= 1048576, "provider_output_limit")
        log.seek(0)
        proposal = receipt([json.loads(line, object_pairs_hook=unique) for line in log], api)
        require(proc.returncode == 0, "provider_failed")
        return proposal
