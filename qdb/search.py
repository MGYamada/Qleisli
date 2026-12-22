"""Finite exact diagnostic and the shared bounded plan language."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
from itertools import product

GATES = {"I": (1, 0, 0, 1), "X": (0, 1, 1, 0),
         "Z": (1, 0, 0, -1), "H": (1, 1, 1, -1)}
MAX_WORK = 65536
MAX_RULES = 16


def matrix(rows):
    """Entry numerators with a common denominator (sqrt 2)^exponent."""
    factors = []
    exponent = 0
    for wire in zip(*rows, strict=True):
        a, b, c, d = GATES["I"]
        for gate_name in wire:
            e, f, g, h = GATES[gate_name]
            a, b, c, d = a*e+b*g, a*f+b*h, c*e+d*g, c*f+d*h
            exponent += gate_name == "H"
        factors.append((a, b, c, d))
    values = factors[0]
    if len(factors) == 2:
        # Each ordinal is low + 2*high. Vary the first wire fastest on
        # both axes of the row-major matrix used for witness coordinates.
        low, high = factors
        values = tuple(low[2*lo_row+lo_col] * high[2*hi_row+hi_col]
                       for hi_row, lo_row, hi_col, lo_col in product(range(2), repeat=4))
    while exponent >= 2 and all(n % 2 == 0 for n in values):
        values = tuple(n // 2 for n in values)
        exponent -= 2
    return values, exponent


def difference(goal):
    rows = goal["matrix_product"]
    target = [goal["claim"] * goal["width"]]
    actual, scale = matrix(rows)
    expected, _ = matrix(target)
    width = 2 ** goal["width"]
    for i, (a, b) in enumerate(zip(actual, expected, strict=True)):
        # b is integral. Odd powers of sqrt(2) cannot cancel a nonzero integer.
        if (a or b) and (scale % 2 or a != b * 2**(scale // 2)):
            return dict(row=i // width, column=i % width, expected=str(b),
                        actual=str(a) if not scale or not a else f"{a}/sqrt(2)^{scale}")
    return None


class Refusal(Exception):
    pass


def require(ok, reason="invalid_proposal"):
    if not ok:
        raise Refusal(reason)


def charge(stats, amount):
    require(stats["work"] + amount <= MAX_WORK, "work_limit")
    stats["work"] += amount


def simple(action):
    return dict(action=action, start=0, count=0, lemmas=[])


def decode(rows, plan, stats):
    """A run of adjacent nested cuts. IDs are positions in the lemma table."""
    require(type(plan) is dict and plan.keys() == simple("").keys())
    action, start, count, lemmas = (plan[k] for k in simple(""))
    require(type(start) is int and type(count) is int and type(lemmas) is list)
    if action in ("unitary_equiv", "abstain"):
        require(plan == simple(action))
        return [], [], rows, []
    require(action == "reduce" and 1 <= len(lemmas) <= MAX_RULES)
    require(1 <= count <= len(rows)//2 and count-1 <= start < len(rows), "invalid_cut")
    by_lhs = {}
    for i, lemma in enumerate(lemmas):
        require(type(lemma) is dict and set(lemma) == {"lhs", "rhs"})
        lhs, rhs = lemma["lhs"], lemma["rhs"]
        require(type(lhs) is list and type(rhs) is list and 1 <= len(rhs) <= 4)
        require(len(lhs) == len(rhs)+2 and lhs[1:-1] == rhs)
        for symbol in lhs:
            require(type(symbol) is str and len(symbol) == len(rows[0])
                    and all(g in GATES for g in symbol))
        require(tuple(lhs) not in by_lhs and rhs == lemmas[0]["rhs"])
        by_lhs[tuple(lhs)] = i
    core = lemmas[0]["rhs"]
    end = start + len(core) + 2
    require(end+count-1 <= len(rows), "invalid_cut")
    require(rows[start+1:end-1] == core, "wrong_site")
    ids = []
    for i in range(count):
        match = (rows[start-i], *core, rows[end-1+i])
        charge(stats, len(match))
        require(match in by_lhs, "wrong_site")
        ids.append(by_lhs[match])
    require(len(set(ids)) == len(lemmas), "unused_lemma")
    before, after = rows[:start-count+1], rows[end+count-1:]
    require(len(before)+len(after) <= 4, "invalid_cut")
    stats.update(lemmas=len(lemmas), applications=len(ids), reuse=len(ids)-len(lemmas))
    return ids, before, core, after


def enumerate_plans(rows, stats):
    """Try cuts by increasing residual size. No gate pattern or target is seeded."""
    for residual in range(5):
        for size in range(1, 5):
            n = len(rows)-size-residual
            if n < 2 or n % 2:
                continue
            count = n//2
            for prefix in range(residual+1):
                stats["candidates"] += 1
                start = prefix+count-1
                core = rows[start+1:start+1+size]
                table = {}
                for offset in range(count):
                    charge(stats, size+2)
                    lhs = (rows[start-offset], *core, rows[start+size+1+offset])
                    if lhs not in table:
                        charge(stats, len(lhs)+len(core))
                        if len(table) >= MAX_RULES or matrix(lhs) != matrix(core):
                            break
                        table[lhs] = dict(lhs=list(lhs), rhs=core)
                else:
                    return dict(action="reduce", start=start, count=count,
                                lemmas=list(table.values()))
    stats["candidates"] += 1
    return simple("unitary_equiv")
