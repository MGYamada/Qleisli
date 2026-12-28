"""qRAII callbacks for the pinned, isolated QDB transport. No project text."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.


class Refusal(Exception):
    pass


def require(ok, reason="invalid_proposal"):
    if not ok:
        raise Refusal(reason)


def schema(width):
    def record(**fields):
        return dict(type="object", properties=fields, required=list(fields),
                    additionalProperties=False)
    axis = dict(type="integer", minimum=0, maximum=width)
    return record(action=dict(type="string", enum=["inverse", "abstain"]),
                  occurrence=dict(type="integer", minimum=0, maximum=1),
                  operation=record(gate=dict(type="string", enum=["cnot", "toffoli", "z"]),
                                   axes=dict(type="array", items=axis, maxItems=width+1)))


def prompt(goal, stats):
    return """Complete the exit of a quantum function. No tools, prose or code.
Input data occupy axes 0 to width-1; one fresh scratch starts at zero.
The word W lists gates in execution order on absolute axes (target last).
CNOT and Toffoli flip the target when all controls are one. Z negates
the amplitude of one. CZ negates the amplitude of 11. Find ONE operation
C at the exit such that C W |data,0> = |logical(data),0> for all inputs,
including exact phase. Give the zero-based occurrence in W whose inverse
you are applying and its exact gate and axes. These gates are involutions.
Use action inverse, or abstain if you cannot solve. JSON schema only.
""" + canonical(goal)


def solve():
    api = dict(launches=0)
    try:
        goal = json.load(sys.stdin, object_pairs_hook=unique)
        with tempfile.TemporaryDirectory(prefix="qraii-") as directory:
            candidate = invoke(goal, CODEX, api, Path(directory), {})
        require(api["estimated_nanousd"] <= 10000000, "usage_limit")
        require(len(canonical(candidate)) <= 512, "proposal_limit")
        require(type(candidate) is dict and candidate.get("action") != "abstain", "abstained")
        return dict(api=api, candidate=candidate, status="proposed")
    except Refusal as error:
        return dict(api=api, status=str(error))
    except (OSError, subprocess.SubprocessError, ValueError, TypeError, KeyError, RecursionError):
        return dict(api=api, status="provider_failed")


print(canonical(solve()), end="")
