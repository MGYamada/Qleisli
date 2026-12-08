"""Check the wide Lean sources and prepare the shared compiled audit.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""

import argparse
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(ROOT / "scripts"))

from check_docs import lean_imports
from check_lean_kernel import source_errors, test_module, transport_module


def check_sources(directory, modules):
    for module in modules:
        path = directory / f"{module}.lean"
        if not path.is_file() or path.is_symlink():
            raise ValueError(f"Expected a regular Lean source: {path}")
        source = path.read_text(encoding="utf-8")
        for dependency in lean_imports(source):
            allowed = (dependency in modules or
                       dependency.split(".")[0] in {"Init", "Std", "Lean", "QleisliKernel"} or
                       (dependency != "Main" and transport_module(dependency)))
            if not allowed or test_module(dependency):
                raise ValueError(f"{path.name}: forbidden wide import {dependency}")
        errors = source_errors(source)
        if errors:
            raise ValueError(f"{path.name}: " + "\n".join(errors))


def prepare(stock_audit, wide_entry, modules):
    owned = ", ".join(f"`{module}" for module in modules)
    entry_check = ('  unless kernelChecked > 0 && present.contains `Main do\n'
                   '    throwError "No executable project declarations were audited"')
    replacements = [
        ("import Main\n", f"import {wide_entry}\n"),
        ("name == `Main", f"([{owned}] : List Name).contains name"),
        ("checkImports env `Main true", f"checkImports env `{wide_entry} true"),
        (entry_check, entry_check.replace("`Main", f"`{wide_entry}") +
         f"\n  for moduleName in ([{owned}] : List Name) do\n"
         "    unless runtimeModules.contains moduleName && present.contains moduleName do\n"
         '      throwError "No executable import and audited declarations for {moduleName}"'),
    ]
    for original, replacement in replacements:
        if stock_audit.count(original) != 1:
            raise ValueError("Review the stock audit entry before staging the wide audit")
        stock_audit = stock_audit.replace(original, replacement)
    return stock_audit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    parser.add_argument("modules", nargs="+")
    args = parser.parse_args()
    modules = args.modules
    if len(modules) != len(set(modules)) or any(not re.fullmatch(r"[A-Z][A-Za-z0-9_]*", name) for name in modules):
        parser.error("expected distinct flat Lean module names in build order")
    try:
        check_sources(Path(__file__).resolve().parent, modules)
        stock = (ROOT / "lean-kernel" / "Audit.lean").read_text(encoding="utf-8")
        args.output.write_text(prepare(stock, modules[-1], modules), encoding="utf-8")
    except (OSError, ValueError) as error:
        parser.exit(1, f"Wide checker source audit failed: {error}\n")
    print(f"Checked {len(modules)} wide Lean source modules.")


if __name__ == "__main__":
    main()
