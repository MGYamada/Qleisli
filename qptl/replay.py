"""Pinned replay of the two QPTL v1 examples in an independent Lean process."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
MODULES = ("Dagger", "FiniteMatrix", "OrderedCircuit", "UnitaryEquiv")
BIT = "Matrix Basis.bit.Label Basis.bit.Label ℂ"


def examples():
    """Build goals and proof entry points here, never from a supplied receipt."""
    return [
        dict(subject=["bit", "H", "H"], assumptions=[],
             goal="denote (.seq .h .h) = denote (.identity .bit)",
             tactic="unitary_equiv"),
        dict(subject=["bit", "repeat", "H", "H"],
             assumptions=[f"U : Nat → {BIT}", "base : U 0 = 1",
                          "step : ∀ n, U (n + 1) = denote (.seq .h .h) * U n"],
             goal="∀ n, U n = 1", tactic="unitary_equiv_family base step"),
    ]


def run(*command, cwd=ROOT, source=None):
    return subprocess.run(command, cwd=cwd, input=source, check=True,
                          text=True, stdout=subprocess.PIPE).stdout.strip()


def digest(path):
    return sha256((ROOT / path).read_bytes()).hexdigest()


def environment(commit):
    if run("git", "rev-parse", "HEAD") != commit:
        raise ValueError("expected the exact checked-out QPTL source commit")
    paths = ["lean-toolchain", "lake-manifest.json", "lakefile.toml", "replay.py"]
    paths.extend(f"QPTL/{m}.lean" for m in MODULES)
    for path in paths:
        pinned = subprocess.check_output(["git", "show", f"{commit}:qptl/{path}"], cwd=ROOT)
        if pinned != (ROOT / path).read_bytes():
            raise ValueError(f"changed QPTL source: {path}")
    manifest = json.loads((ROOT / "lake-manifest.json").read_bytes())
    revisions = {p["name"]: p["rev"] for p in manifest["packages"]}
    for name, rev in revisions.items():
        directory = ROOT / ".lake/packages" / name
        if (run("git", "rev-parse", "HEAD", cwd=directory) != rev or
                run("git", "status", "--porcelain", "--untracked-files=no", cwd=directory)):
            raise ValueError(f"dependency checkout differs from lock: {name}")
    run("lake", "build", "QPTL")
    lean = run("lake", "env", "lean", "--version")
    pin = (ROOT / "lean-toolchain").read_text().strip()
    if not lean.startswith(f"Lean (version {pin.split(':v')[-1]},"):
        raise ValueError("Lean differs from toolchain")
    return dict(schema="qptl.ordered-examples.v1", commit=commit, lean=lean,
                toolchain=pin, mathlib=revisions["mathlib"], manifest=digest("lake-manifest.json"),
                sources={path: digest(path) for path in paths},
                modules={m: digest(f".lake/build/lib/lean/QPTL/{m}.olean") for m in MODULES},
                examples=examples())


def encoded(value):
    return json.dumps(value, sort_keys=True, ensure_ascii=False, indent=2) + "\n"


def verify(request, receipt):
    # Canonical bytes reject duplicate keys, extra fields and type substitutions.
    if encoded(request).encode() != receipt:
        raise ValueError("QPTL environment, subject or proposition mismatch")


def regression(request):
    for field in ("lean", "toolchain", "mathlib", "manifest", "commit", "modules", "sources",
                  "subject", "goal", "assumptions", "tactic"):
        changed = deepcopy(request)
        if field in ("modules", "sources"):
            changed[field][next(iter(changed[field]))] = "0" * 64
        elif field in changed:
            changed[field] += "-different"
        elif field == "assumptions":
            changed["examples"][1][field].reverse()
        elif field == "subject":
            changed["examples"][0][field] = ["bit", "X", "X"]
        elif field == "goal":
            changed["examples"][0][field] = "denote (.seq .x .x) = denote (.identity .bit)"
        else:
            changed["examples"][0][field] = "unitary_equiv (4096)"
        try:
            verify(request, encoded(changed).encode())
        except ValueError:
            continue
        raise RuntimeError(f"accepted changed {field}")


def check_axioms(output, names):
    allowed = {"propext", "Classical.choice", "Quot.sound"}
    for name in names:
        prefix = f"'{name}' "
        reports = [line.removeprefix(prefix) for line in output.splitlines()
                   if line.startswith(prefix)]
        if reports == ["does not depend on any axioms"]:
            continue
        start = "depends on axioms: ["
        if (len(reports) != 1 or not reports[0].startswith(start)
                or not reports[0].endswith("]")
                or not set(reports[0][len(start):-1].split(", ")) <= allowed):
            raise ValueError(f"missing or unexpected axioms for {name}: {reports}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit", required=True)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--replay", type=Path)
    args = parser.parse_args()
    request = environment(args.commit)
    if args.replay:
        verify(request, args.replay.read_bytes())
    regression(request)
    source = ["import QPTL.UnitaryEquiv", "open QPTL.OrderedCircuit"]
    names = []
    for index, case in enumerate(request["examples"]):
        name = f"qptlReplay{index}"
        names.append(name)
        context = " ".join(f"({a})" for a in case["assumptions"])
        source.append(f"theorem {name} {context} : {case['goal']} := by {case['tactic']}")
        source.append(f"#print axioms {name}")
    output = run("lake", "env", "lean", "-DwarningAsError=true", "--stdin",
                 source="\n".join(source) + "\n")
    check_axioms(output, names)
    if args.record:
        with args.record.open("xb") as output:
            output.write(encoded(request).encode())
    print("Kernel-checked two QPTL obligations and refused 11 changed bindings")


if __name__ == "__main__":
    main()
