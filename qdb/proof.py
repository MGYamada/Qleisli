"""Render only typed circuit data. The goal is frozen before any local rewrite."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import re

ATOMS = {"H": ".h", "X": ".x", "Z": ".z", "I": "(.identity .bit)"}
LIFT = """
def sandwich (a b inner : C) : C := .seq b (.seq inner a)
theorem liftStep {a b inner : C}
    (step : denote (sandwich a b center) = denote center)
    (previous : denote inner = denote center) :
    denote (sandwich a b inner) = denote center := by
  unfold sandwich at *
  simp only [denote_seq, previous] at *
  exact step
"""


def term(rows):
    if len(rows) == 1:
        row = rows[0]
        if len(row) == 1:
            return ATOMS[row]
        return f"(.tensor {ATOMS[row[0]]} {ATOMS[row[1]]})"
    mid = len(rows)//2
    return f"(.seq {term(rows[mid:])} {term(rows[:mid])})"


def render(goal, plan, stats):
    rows = goal["matrix_product"]
    ids, prefix, core, suffix = decode(rows, plan, stats)
    require(plan["action"] != "abstain", "abstained")
    basis = ".bit" if goal["width"] == 1 else "(.pair .bit .bit)"
    target = ".z" if goal["claim"] == "Z" else f"(.identity {basis})"
    header = ["import QPTL.UnitaryEquiv", "open QPTL.OrderedCircuit",
              "namespace QDB", f"abbrev C := Circuit {basis}"]
    # A proof charges the full simplifier allowance in units of 256 steps,
    # regardless of early exit. Count each lift and final composition too.
    charge(stats, 16 + len(rows) + len(ids) + 1)
    stats["tactic_calls_reserved"] = len(plan["lemmas"])+1
    if not ids:
        header += [f"theorem original : denote {term(rows)} = denote {target} := by",
                   "  unitary_equiv"]
    else:
        charge(stats, sum(16+len(r["lhs"])+len(core) for r in plan["lemmas"]))
        header += [f"def center : C := {term(core)}", LIFT]
        for i, lemma in enumerate(plan["lemmas"]):
            lhs = lemma["lhs"]
            header.extend([
                f"theorem lemma{i} : denote (sandwich {term(lhs[:1])} {term(lhs[-1:])} center)"
                " = denote center := by",
                "  unfold sandwich center", "  unitary_equiv"])
        previous, proof = "center", "(rfl : denote center = denote center)"
        # Build the statement from the ORIGINAL slices. Only proof references
        # come from the validated table. Chunking bounds elaborator stack depth.
        for i, index in enumerate(ids):
            start = plan["start"]-i
            end = plan["start"]+len(core)+1+i
            previous = f"(sandwich {term([rows[start]])} {term([rows[end]])} {previous})"
            proof = f"(liftStep lemma{index} {proof})"
            if i % 8 == 7 or i+1 == len(ids):
                header += [f"def part{i} : C := {previous}",
                           f"theorem eq{i} : denote part{i} = denote center := {proof}"]
                previous, proof = f"part{i}", f"eq{i}"

        def surround(name):
            if prefix:
                name = f"(.seq {name} {term(prefix)})"
            if suffix:
                name = f"(.seq {term(suffix)} {name})"
            return name

        header += [f"theorem finish : denote {surround('center')} = denote {target} := by",
                   "  unfold center", "  unitary_equiv",
                   f"theorem original : denote {surround(previous)} = denote {target} := by"]
        if prefix or suffix:
            header += ["  have finalEq := finish",
                       f"  simp only [denote_seq, {proof}] at *", "  exact finalEq"]
        else:
            header += [f"  exact Eq.trans {proof} finish"]
    header += ["#print axioms original", "end QDB"]
    return "\n".join(header) + "\n"


def verify(lean, path, source, work):
    (work / "Check.lean").write_text(source)
    env = {"HOME": str(work), "PATH": SYSTEM, "LEAN_PATH": path, "TMPDIR": str(work)}
    run = subprocess.run([lean, "-j1", "-DwarningAsError=true", "-DautoImplicit=false",
                          "-o", "Check.olean", "Check.lean"], env=env, cwd=work,
                         stdin=subprocess.DEVNULL, capture_output=True, timeout=120)
    output = run.stdout.decode(errors="replace")
    if run.returncode:
        if "maximum number of steps" in output or "maximum number of heartbeats" in output:
            raise Refusal("tactic_limit")
        raise Refusal("proof_failed")
    axioms = re.fullmatch(r"'QDB.original' depends on axioms: \[([^\]]*)\]", output.strip())
    require(axioms and set(axioms[1].split(", ")) <= {"propext", "Classical.choice", "Quot.sound"},
            "assumption_audit")
    return sorted(axioms[1].split(", "))
