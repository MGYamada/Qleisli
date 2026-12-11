#!/usr/bin/env python3
"""Check that every reference in the wide R∞ evidence ledger exists (#823, #339).

The ledger is the table under "## Wide R∞ evidence ledger" in
lean-kernel/rinf-scalar.md. Its rows are E1 to E16 in order. In the "Executed
definition" and "Evidence" columns every code span is a reference:

- `job:NAME` names a CI job of .github/workflows by its id or its name;
- `PATH::NAME` names a function, test or declaration in that repository file;
- a span with a `/` or a file extension is a repository path;
- anything else is the full name of a Lean declaration in lean-kernel or the
  denotation proof, including its namespace.

Every evidence cell must name at least one evidence class and one reference.
The check reads files only; it does not run the evidence.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
LEDGER = "lean-kernel/rinf-scalar.md"
HEADING = "## Wide R∞ evidence ledger"
ROWS = tuple(f"E{number}" for number in range(1, 17))
CLASSES = ("K", "QPTL", "V", "X", "T", "A")
LEAN_ROOTS = ("lean-kernel/QleisliKernel", "lean-kernel/Protocol", "research/rinf-scalar-denotation")
LEAN_NAME = r"[^\W\d][\w']*(?:\.[^\W\d][\w']*)*"
LEAN_SCOPE = re.compile(rf"(namespace|(?:(?:noncomputable|public|private)\s+)*section|end)(?:\s+({LEAN_NAME}))?")
LEAN_DECLARATION = re.compile(rf"(?:@\[[^\]]*\]\s*)*(?:(?:private|protected|noncomputable)\s+)*"
                              rf"(?:theorem|lemma|def|abbrev|structure|inductive|instance|opaque)\s+({LEAN_NAME})")
LEAN_NON_CODE = re.compile(r'--[^\n]*|"(?:\\.|[^"\\])*"|/-')
LEAN_BLOCK_DELIMITER = re.compile(r"/-|-/")


FUNCTION = {
    ".rs": r"\bfn\s+{name}\b",
    ".py": r"\bdef\s+{name}\b",
    ".jl": r"\bfunction\s+{name}\b",
}
CODE = re.compile(r"`([^`]+)`")
EXTENSION = re.compile(r"\.(?:bin|c|h|jl|json|lean|lock|md|py|rs|sh|toml|txt|wire|ya?ml)$")


def table(text):
    """The ledger rows as (row, obligation, definition, evidence) cells."""
    _, found, rest = text.partition(f"\n{HEADING}\n")
    if not found:
        raise ValueError(f"{LEDGER} has no {HEADING!r} section")
    section = re.split(r"\n## ", rest, maxsplit=1)[0]
    rows = []
    for line in section.splitlines():
        if not line.startswith("| E"):
            continue
        cells = [cell.strip() for cell in line.strip().strip("|").split(" | ")]
        if len(cells) != 4:
            raise ValueError(f"ledger row has {len(cells)} cells, expected 4: {line[:60]}")
        rows.append(tuple(cells))
    return rows


def job_names(root):
    """Job ids and static job names (matrix names up to the expansion) in every workflow."""
    names = set()
    for workflow in sorted((root / ".github/workflows").glob("*.y*ml")):
        text = workflow.read_text(encoding="utf-8")
        jobs = text.partition("\njobs:\n")[2]
        names.update(re.findall(r"(?m)^  ([A-Za-z0-9_-]+):\s*$", jobs))
        for name in re.findall(r"(?m)^    name:\s*(.+?)\s*$", jobs):
            names.add(name.split(" ${{")[0].split(" (${{")[0].strip("'\""))
    return names


def lean_code(source):
    """Mask comments and strings, preserving declaration lines."""
    code, cursor = [], 0
    while marker := LEAN_NON_CODE.search(source, cursor):
        code.append(source[cursor:marker.start()])
        cursor = marker.end()
        if marker[0] == "/-":
            depth = 1
            for delimiter in LEAN_BLOCK_DELIMITER.finditer(source, cursor):
                depth += 1 if delimiter[0] == "/-" else -1
                if depth == 0:
                    cursor = delimiter.end()
                    break
            else:
                raise ValueError("unclosed Lean block comment")
        code.append(re.sub(r"[^\n]", " ", source[marker.start():cursor]))
    code.append(source[cursor:])
    return "".join(code)


def lean_qualified(namespace, name):
    if name.startswith("_root_."):
        return name.removeprefix("_root_.")
    return f"{namespace}.{name}" if namespace else name


def lean_names(path):
    """Index source declarations with the namespace active at their definition."""
    names = set()
    namespaces = [""]
    for line in lean_code(path.read_text(encoding="utf-8")).splitlines():
        line = line.strip()
        scope = LEAN_SCOPE.fullmatch(line)
        if scope:
            command, name = scope.groups()
            if command == "namespace" and name:
                namespaces.append(lean_qualified(namespaces[-1], name))
            elif command.endswith("section"):
                namespaces.append(namespaces[-1])
            elif command == "end" and len(namespaces) > 1:
                namespaces.pop()
        elif declaration := LEAN_DECLARATION.match(line):
            names.add(lean_qualified(namespaces[-1], declaration[1]))
    return names


def lean_declarations(root):
    declared = set()
    for base in LEAN_ROOTS:
        for path in (root / base).rglob("*.lean"):
            if ".lake" not in path.parts:
                declared.update(lean_names(path))
    return declared


def resolve(root, reference, jobs, declarations):
    """None if `reference` exists, otherwise the problem."""
    if reference.startswith("job:"):
        return None if reference[4:] in jobs else f"no CI job {reference[4:]!r}"
    if "::" in reference:
        path, name = reference.split("::", 1)
        file = root / path
        if not file.is_file():
            return f"no file {path}"
        if file.suffix == ".lean":
            return None if name in lean_names(file) else f"{path} defines no {name}"
        pattern = FUNCTION.get(file.suffix)
        if pattern is None or not re.search(pattern.format(name=re.escape(name)), file.read_text(encoding="utf-8")):
            return f"{path} defines no {name}"
        return None
    if "/" in reference or EXTENSION.search(reference):
        return None if (root / reference).exists() else f"no path {reference}"
    if not re.fullmatch(LEAN_NAME, reference):
        return f"unreadable reference {reference!r}"
    return None if reference in declarations else f"no Lean declaration {reference}"


def check(root=ROOT):
    rows = table((root / LEDGER).read_text(encoding="utf-8"))
    problems = []
    found = tuple(row[0] for row in rows)
    if found != ROWS:
        problems.append(f"ledger rows are {', '.join(found)}; expected E1 to E16 in order")
    jobs, declarations = job_names(root), lean_declarations(root)
    count = 0
    for row, _, definition, evidence in rows:
        if not any(re.search(rf"(?:^|[;,] |\b and ){re.escape(name)} ", evidence) for name in CLASSES):
            problems.append(f"{row}: the evidence names no class ({', '.join(CLASSES)})")
        if not CODE.search(evidence):
            problems.append(f"{row}: the evidence has no reference")
        for reference in CODE.findall(definition) + CODE.findall(evidence):
            count += 1
            problem = resolve(root, reference, jobs, declarations)
            if problem:
                problems.append(f"{row}: {problem}")
    return problems, count


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args(argv)
    try:
        problems, count = check(args.root)
    except (OSError, ValueError) as error:
        problems, count = [str(error)], 0
    if problems:
        print("\n".join(f"wide R∞ ledger: {problem}" for problem in problems), file=sys.stderr)
        return 1
    print(f"wide R∞ ledger: {len(ROWS)} rows, {count} references resolved")
    return 0


if __name__ == "__main__":
    sys.exit(main())
