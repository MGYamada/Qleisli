#!/usr/bin/env python3
"""Check that the R∞ scalar limits agree in the word codec, the GMP crate and the Lean kernel (#823).

Each limit is read from its definition (a literal or a product of literals and
earlier limits in the same file) and must have one value everywhere.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import ast
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
WORD = "src/exact_scalar.rs"
WIDE = "rinf-gmp/arithmetic/src/lib.rs"
SPARSE = "rinf-gmp/arithmetic/src/sparse.rs"
LEAN = "lean-kernel/QleisliKernel/RInfScalar.lean"
LEAN_WIDE = "lean-kernel/QleisliKernel/RInfScalar/WidePhase.lean"
LIMITS = {
    "exponent": ((WORD, "MAX_EXPONENT"), (WIDE, "MAX_EXPONENT"), (LEAN, "maxExponent")),
    "terms": ((WORD, "MAX_TERMS"), (SPARSE, "MAX_TERMS"), (LEAN, "maxTerms")),
    "product pairs": ((WORD, "MAX_PRODUCT_PAIRS"), (SPARSE, "MAX_PRODUCT_PAIRS"), (LEAN, "maxProductPairs")),
    "normalized terms": ((WORD, "MAX_NORMALIZE_TERMS"), (LEAN, "maxNormalizeTerms")),
    "wire bytes": ((WORD, "MAX_WIRE_BYTES"), (WIDE, "MAX_WIRE_BYTES"), (LEAN, "maxWireBytes")),
    "wide work bits": ((WIDE, "MAX_WIDE_BITS"), (LEAN_WIDE, "maxWideWorkBits")),
}
OPERATORS = {ast.Add: lambda a, b: a + b, ast.Sub: lambda a, b: a - b,
             ast.Mult: lambda a, b: a * b, ast.Pow: lambda a, b: a ** b}


def definition(text, path, name):
    """The right-hand side of one Rust `const` or Lean `def`."""
    if path.endswith(".rs"):
        pattern = rf"^\s*(?:pub(?:\([^)]*\))?\s+)?const\s+{name}\s*:[^=]+=\s*([^;]+);"
    else:
        pattern = rf"^\s*(?:private\s+)?def\s+{name}\s*(?::\s*\w+\s*)?:=\s*([^\n-]+?)\s*(?:--.*)?$"
    matches = re.findall(pattern, text, re.MULTILINE)
    if len(matches) != 1:
        raise ValueError(f"{path}: expected one definition of {name}, found {len(matches)}")
    return matches[0]


def evaluate(expression, path, text, depth=0):
    expression = re.sub(r"(?<=\d)_(?=\d)", "", expression).replace("^", "**")

    def value(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return node.value
        if isinstance(node, ast.BinOp) and type(node.op) in OPERATORS:
            return OPERATORS[type(node.op)](value(node.left), value(node.right))
        if isinstance(node, ast.Name) and depth < 4:
            return evaluate(definition(text, path, node.id), path, text, depth + 1)
        raise ValueError(f"{path}: unsupported limit expression {expression!r}")

    return value(ast.parse(expression, mode="eval").body)


def check(root=ROOT):
    problems = []
    texts = {}
    for limit, sites in LIMITS.items():
        values = {}
        for path, name in sites:
            text = texts.setdefault(path, (root / path).read_text())
            try:
                values[f"{path}:{name}"] = evaluate(definition(text, path, name), path, text)
            except (ValueError, SyntaxError) as error:
                problems.append(str(error))
        if len(set(values.values())) > 1:
            problems.append(f"the {limit} limit differs: " + ", ".join(f"{k} = {v}" for k, v in values.items()))
    return problems


def main():
    problems = check()
    for problem in problems:
        print(f"R∞ limits: {problem}", file=sys.stderr)
    if problems:
        sys.exit(1)
    print(f"R∞ limits: {len(LIMITS)} limits agree across Rust and Lean")


if __name__ == "__main__":
    main()
