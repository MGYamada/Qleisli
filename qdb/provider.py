"""A single opt-in Codex launch. No chat login, tools, workspace or model fallback."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import signal

CODEX = "/opt/homebrew/bin/codex"
CODEX_SHA = "dff4bebb18d09865a49a8175b4872cbeebeef752e60cdce0d061fa94ad5ab7bf"
MODEL = "gpt-6-luna"


def schema(width):
    def record(**properties):
        return dict(type="object", properties=properties, required=list(properties),
                    additionalProperties=False)

    def array(value, length):
        return dict(type="array", items=value, maxItems=length)

    layer = dict(type="string", enum=["".join(p) for p in product("IHXZ", repeat=width)])
    number = dict(type="integer", minimum=0, maximum=4096)
    return record(action=dict(type="string", enum=["unitary_equiv", "reduce", "abstain"]),
                  start=number, count=number, lemmas=array(record(lhs=array(layer, 6),
                                                                rhs=array(layer, 4)), MAX_RULES))


def prompt(goal):
    return """Propose a proof of this exact matrix equality. Global phase matters.
Use only the supplied JSON format. No tools or code. Each layer is a tensor in
written low, high order. H, X, Z, I are Hadamard, Pauli X, Pauli Z, identity.
Arrays are matrix products from left to right. Indices start at zero.
unitary_equiv tries the whole equation with a 4096-step simplifier.
For unitary_equiv or abstain use start=count=0 and an empty lemma list.
reduce selects an initial cut at layer start, and count consecutive rewrites.
Each local lemma must prove lhs = rhs by unitary_equiv. Its lhs adds one
layer on each side of its rhs. Choose one common rhs of 1 to 4 layers.
At rewrite i (from zero), match a listed lhs exactly at start-i in the
CURRENT product and replace it by rhs. Each distinct lhs is its own lemma ID.
List each used lemma once. Up to 4 layers outside the rewritten region may
remain for the final unitary_equiv. Do not change the goal.
""" + canonical(dict(basis=["Bit"]*goal["width"], product=goal["matrix_product"],
                     target=goal["claim"]*goal["width"], assumptions=[]))


def unique(pairs):
    obj = dict(pairs)
    require(len(obj) == len(pairs))
    return obj


def receipt(events, api):
    messages, usages, errors = [], [], []
    for item in events:
        if item.get("type") == "turn.completed":
            usages.append(item.get("usage"))
        elif item.get("type") == "item.completed":
            body = item["item"]
            if body["type"] == "agent_message":
                messages.append(body["text"])
            else:
                require(body["type"] == "reasoning", "unapproved_item")
        elif item.get("type") in ("turn.failed", "error"):
            errors.append(str(item).lower())
    if len(usages) == 1 and isinstance(usages[0], dict):
        inp, cache, out = (usages[0].get(k) for k in
                           ("input_tokens", "cached_input_tokens", "output_tokens"))
        if all(type(n) is int and 0 <= n < 10**9 for n in (inp, cache, out)) and cache <= inp:
            api.update(input_tokens=inp, cached_input_tokens=cache, output_tokens=out,
                       estimated_nanousd=100*(inp-cache)+10*cache+500*out)
    if not messages:
        for reason, markers in [
            ("model_unavailable", ["model_not_found", "does not exist", "not supported", "no access"]),
            ("authentication", ["401", "403", "authentication", "incorrect api key"]),
            ("quota", ["429", "quota", "rate limit"]),
            ("transport", ["stream disconnected", "connection reset", "network error"])
        ]:
            require(not any(m in error for m in markers for error in errors), reason)
        raise Refusal("provider_failed")
    require(len(messages) == 1 and len(messages[0]) <= 8192)
    return json.loads(messages[0], object_pairs_hook=unique)


def invoke(goal, codex, api, work):
    require(codex == CODEX and checksum(Path(codex)) == CODEX_SHA, "provider_unavailable")
    text, contract = prompt(goal), schema(goal["width"])
    api.update(model=MODEL, effort="high", timeout_seconds=60, launches=0,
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
           "-c", 'web_search="disabled"', "-c", 'model_reasoning_effort="high"',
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
            proc.communicate(text.encode(), timeout=60)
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
