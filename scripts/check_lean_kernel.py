#!/usr/bin/env python3
"""Check the no-Mathlib executable package's source/import/build policy.

This review guard is complemented by lean-kernel/Audit.lean's compiled audit;
it is not a sandbox for malicious Lean metaprograms or a compiler proof.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import argparse
from collections import deque
import json
from pathlib import Path
import re
import sys
import tomllib

from check_docs import LEAN_NAME, lean_imports


ROOT = Path(__file__).resolve().parent.parent
TOOLCHAIN = "leanprover/lean4:v4.35.0"
LAKE_BUILD = {
    "name": "qleisli_kernel",
    "defaultTargets": ["QleisliKernel", "qleisli-kernel"],
    "lean_lib": [{"name": "QleisliKernel", "roots": ["QleisliKernel", "Protocol"],
                  "globs": ["QleisliKernel.*", "Protocol.*", "Cli.+"]}],
    "lean_exe": [{"name": "qleisli-kernel", "root": "Main"}],
    "leanOptions": {"autoImplicit": False, "warningAsError": True},
}
FORBIDDEN = {
    "unsafe", "partial", "axiom", "sorry", "admit", "native_decide",
    "noncomputable", "implemented_by", "extern", "csimp", "run_cmd",
    "elab", "elab_rules", "macro", "macro_rules", "initialize",
    "builtin_initialize", "run_elab", "run_meta", "by_elab", "run_tac",
    "syntax", "command_elab", "term_elab", "tactic", "builtin_command_elab",
    "builtin_term_elab", "builtin_tactic", "sorryAx", "ofReduceBool", "trustCompiler",
    "addDecl", "skipKernelTC", "ParserDescr", "TrailingParserDescr",
    "leading_parser", "trailing_parser", "declare_syntax_cat", "register_parser_alias",
}
FORBIDDEN.update(
    prefix + name
    for prefix in ("", "builtin_")
    for name in ("simproc", "dsimproc", "simproc_decl", "dsimproc_decl", "simproc_pattern",
                 "cbv_simproc", "cbv_simproc_decl", "cbv_simproc_pattern")
)
TOKEN = re.compile(r"[^\W\d][\w'.]*", re.UNICODE)
RAW_START = re.compile(r'r(#*)"')
CHAR_LITERAL = re.compile(r"'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^'\\])'", re.DOTALL)


def lake_config_errors(package: Path) -> list[str]:
    alternate = package / "lakefile.lean"
    errors = []
    if alternate.exists() or alternate.is_symlink():
        errors.append("executable kernel must use only lakefile.toml")
    manifest = tomllib.loads((package / "lakefile.toml").read_text(encoding="utf-8"))
    version = manifest.pop("version", None)
    if not isinstance(version, str) or not version:
        errors.append("kernel lakefile.toml must specify a package version")
    if "require" in manifest:
        errors.append("executable kernel must have no external Lake requirements")
        del manifest["require"]
    options = manifest.get("leanOptions")
    if isinstance(options, dict):
        # TOML integers and booleans compare equal in Python. Check the pinned
        # option values by identity before comparing the manifest structure.
        for key, expected in LAKE_BUILD["leanOptions"].items():
            if options.get(key) is not expected:
                errors.append(f"kernel lakefile.toml must pin leanOptions.{key} to {str(expected).lower()}")
    for key in sorted(manifest.keys() | LAKE_BUILD.keys()):
        if key not in manifest or key not in LAKE_BUILD or manifest[key] != LAKE_BUILD[key]:
            errors.append(f"kernel lakefile.toml does not match the approved {key} configuration")
    return errors


class AmbiguousInterpolation(ValueError):
    """The ordinary and interpolated readings disagree on a closing quote."""


def plain_end(text: str, opening: int) -> int:
    index = opening + 1
    while index < len(text) and text[index] != '"':
        index += 2 if text[index] == "\\" else 1
    if index >= len(text):
        raise ValueError("unterminated string")
    return index


MESSAGE_SYNTAX = {
    "throwErrorAt", "throwNamedError", "throwNamedErrorAt", "logNamedError",
    "logNamedErrorAt", "logNamedWarning", "logNamedWarningAt",
}


def contextual_string(tokens: deque[str]) -> bool:
    # In Lean 4.35 a tactic dbg_trace takes str, while term and do syntax
    # accept interpolation. Imported syntax and a local f! can also differ.
    if tokens[-1] in {"dbg_trace", "f!", "m!", "println!", "throwError",
                      "reportIssue!", "reportDbgIssue!", "reportEMatchIssue!"}:
        return True
    if len(tokens) == 4 and tokens[0] in {"Macro.trace", "trace", "trace_goal"}:
        return tokens[1] == "[" and tokens[3] == "]"
    return False


def lean_code(text: str) -> str:
    """Mask comments and plain/raw literals, preserving line coordinates.

    Interpolated strings retain their tokens: Lean expressions inside them
    must not hide a forbidden construct. This intentionally conservative
    scanner is a source-policy check, not a second Lean parser.
    """
    return _mask_lean(text, diagnostic_plain=False)


def _mask_lean(text: str, *, diagnostic_plain: bool) -> str:
    result = list(text)

    def mask(start, end):
        for index in range(start, end):
            if result[index] != "\n":
                result[index] = " "

    # Each interpolated string alternates between its literal text (depth 0)
    # and a Lean expression (positive brace depth). Expressions can contain
    # other interpolations. Keep even literal text visible to token policy.
    interpolations = []
    tokens = deque([""], maxlen=4)
    # Named diagnostics and the At forms have a name or a position term
    # before the message. A string inside a grouped position is separate.
    groups = [False]
    expected_end = None
    index = 0
    while index < len(text):
        if expected_end is not None and index >= expected_end:
            if index != expected_end or not interpolations or interpolations[-1]:
                line = text.count("\n", 0, expected_end) + 1
                raise AmbiguousInterpolation(f"line {line}: ambiguous interpolated string boundary")
            expected_end = None
        if interpolations and not interpolations[-1]:
            char = text[index]
            if char == '"':
                interpolations.pop()
                tokens.append("")
            elif char == "{":
                interpolations[-1] = 1
                tokens.append("{")
                groups.append(False)
            index += 2 if char == "\\" else 1
            continue
        if text[index].isspace():
            index += 1
            continue
        start = index
        if text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif text.startswith("/-", index):
            # As in Lean 4.35, consume the doc marker or the first
            # ordinary character before counting nested comment openers.
            index += 3
            depth = 1
            while index < len(text) and depth:
                if text.startswith("/-", index):
                    depth += 1
                    index += 2
                elif text.startswith("-/", index):
                    depth -= 1
                    index += 2
                else:
                    index += 1
            if depth:
                raise ValueError("unterminated block comment")
        elif raw := RAW_START.match(text, index):
            terminator = '"' + raw[1]
            end = text.find(terminator, raw.end())
            if end < 0:
                raise ValueError("unterminated raw string")
            index = end + len(terminator)
            tokens.append("")
        elif name := LEAN_NAME.match(text, index):
            # Consume primes, final 'r' and «quoted» components as part of
            # the identifier before looking for a new literal or comment.
            tokens.append(name[0])
            if name[0] in MESSAGE_SYNTAX:
                groups[-1] = True
            index = name.end()
            if "«" in name[0]:
                # Keep every component together for the option and attribute
                # checks below. A quoted identifier may itself contain tokens
                # that would start a string or comment outside the identifier.
                plain = re.sub(r"«([^»]*)»", r"\1", name[0])
                result[start:index] = (" " + plain).ljust(index - start)
            continue
        elif text[index] == "«":
            raise ValueError("unterminated identifier escape")
        elif text[index] == '"' and (
            (tokens[-1] == "s!" and (len(tokens) < 2 or tokens[-2] != "."))
            or (not diagnostic_plain and (groups[-1] or contextual_string(tokens)))
        ):
            # Follow the unconditional s! grammar through nested quotations.
            # For contextual syntax, never consume a later declaration on
            # the assumption that the ordinary closing quote starts a term.
            if tokens[-1] != "s!" or (len(tokens) >= 2 and tokens[-2] == "."):
                expected_end = plain_end(text, index)
            groups[-1] = False
            interpolations.append(0)
            tokens.append("")
            index += 1
            continue
        elif text[index] == '"':
            index = plain_end(text, index) + 1
            tokens.append("")
        elif text[index] == "'" and (match := CHAR_LITERAL.match(text, index)):
            index = match.end()
            tokens.append("")
        else:
            if text[index] in "([{":
                groups.append(False)
            elif text[index] in ")]}" and len(groups) > 1:
                groups.pop()
            if interpolations and text[index] in "{}":
                interpolations[-1] += 1 if text[index] == "{" else -1
            tokens.append(text[index])
            index += 1
            continue
        mask(start, index)
    if interpolations:
        raise ValueError("unterminated interpolated string")
    return "".join(result)


def source_errors(text: str) -> list[str]:
    errors = []
    try:
        try:
            code = lean_code(text)
        except AmbiguousInterpolation as error:
            # Refuse unconditionally. The plain reading can additionally
            # locate later commands, including a debug option on another line.
            errors.append(str(error))
            code = _mask_lean(text, diagnostic_plain=True)
    except ValueError as error:
        return [*errors, str(error)]
    # The identifier lexer omits '#'; command evaluation must be checked on the
    # masked source itself. Both forms can perform IO during elaboration.
    for match in re.finditer(r"#\s*eval\b!?", code):
        line = code.count("\n", 0, match.start()) + 1
        errors.append(f"line {line}: forbidden executable-source command {match[0]}")
    # Match attributes in lists without rejecting ordinary named arguments such as init :=.
    for attributes in re.finditer(r"@\[([^\]]*)\]|\battribute\s*\[([^\]]*)\]", code):
        if re.search(r"\b(?:builtin_)?(?:app_)?delab\b", attributes[0]):
            errors.append(f"line {code.count(chr(10), 0, attributes.start()) + 1}: forbidden delab attribute")
        if re.search(r"\b(?:\w+_parser|(?:builtin_)?(?:combinator_)?(?:formatter|parenthesizer))\b",
                     attributes[0]):
            line = code.count("\n", 0, attributes.start()) + 1
            errors.append(f"line {line}: forbidden parser or printer attribute")
        if re.search(r"\b(?:builtin_)?init\b", attributes[0]):
            errors.append(f"line {code.count(chr(10), 0, attributes.start()) + 1}: forbidden initializer attribute")
        if re.search(r"\bexport\b", attributes[0]):
            errors.append(f"line {code.count(chr(10), 0, attributes.start()) + 1}: forbidden export attribute")
    for match in TOKEN.finditer(code):
        token = match[0]
        if token == "syntax":
            # Protocol and CLI errors have a nullary constructor named
            # "syntax". Only its declaration and dot notation are data.
            if match.start() and code[match.start() - 1] == ".":
                continue
            start = code.rfind("\n", 0, match.start()) + 1
            if code[start:match.start()].strip() == "|" and re.match(r"[ \t]*(?:\n|$)", code[match.end():]):
                continue
        if token.rsplit(".", 1)[-1] in FORBIDDEN or token.startswith("debug.") or token == "doc.verso":
            line = code.count("\n", 0, match.start()) + 1
            errors.append(f"line {line}: forbidden executable-source token {token}")
    # Native evaluation can also be requested without the native_decide alias.
    if re.search(r"\bdecide\s*(?:\+\s*native\b|\(\s*config\s*:=\s*\{[^}]*\bnative\s*:=\s*true\b)", code):
        errors.append("native proof evaluation is forbidden")
    return errors


def transport_module(name: str) -> bool:
    """Owned adapters are audited by module origin and forbidden in pure imports."""
    return name in {"Main", "Protocol"} or name.startswith(("Protocol.", "Cli."))


def test_module(name: str) -> bool:
    """Separate audited reduction modules, never production dependencies."""
    return name == "QleisliKernel.Tests" or name.startswith("QleisliKernel.Tests.")


def check_kernel(root: Path) -> tuple[list[str], int]:
    package = root / "lean-kernel"
    errors = []
    sources = {}
    for path in sorted(package.rglob("*.lean")):
        relative = path.relative_to(package)
        if ".lake" in relative.parts or relative.as_posix() == "Audit.lean":
            continue
        name = ".".join(relative.with_suffix("").parts)
        if name == "Tests":
            for error in source_errors(path.read_text(encoding="utf-8")):
                errors.append(f"{path.relative_to(root)}: {error}")
            continue  # Separate reduction tests, never an executable import.
        if not (name == "QleisliKernel" or transport_module(name)
                or name.startswith("QleisliKernel.")):
            errors.append(f"unaudited kernel source module: {name}")
        sources[name] = path
        for error in source_errors(path.read_text(encoding="utf-8")):
            errors.append(f"{path.relative_to(root)}: {error}")

    # Check every production edge, including disconnected modules. Separate
    # test reachability must not make a production helper appear audited.
    test_sources = {name for name in sources if test_module(name)}
    for name in sorted(sources.keys() - test_sources):
        for dependency in lean_imports(sources[name].read_text(encoding="utf-8")):
            if test_module(dependency):
                errors.append(f"production module imports test-only module: {name} -> {dependency}")

    def visit(name, transport, stack, visited, testing=False):
        if name in stack:
            errors.append(f"cyclic kernel import: {name}")
            return
        key = (name, transport)
        if key in visited:
            return
        visited.add(key)
        if test_module(name) and not testing:
            return  # The forbidden production edge was reported above.
        if name not in sources:
            if name == "Init" or name.startswith("Init."):
                return
            if name == "Std" or name.startswith("Std."):
                return
            if transport and (name == "Lean" or name.startswith("Lean.")):
                return
            errors.append(f"missing or forbidden kernel import: {name}")
            return
        if not transport and transport_module(name):
            errors.append(f"pure kernel imports transport module: {name}")
            return
        for dependency in lean_imports(sources[name].read_text(encoding="utf-8")):
            if name.startswith("QleisliKernel.Semantics.") and not (
                    dependency == "Init" or dependency.startswith("Init.") or
                    dependency == "Std" or dependency.startswith("Std.") or
                    dependency.startswith("QleisliKernel.Semantics.")):
                errors.append(f"reference semantics imports checker/transport: {name} -> {dependency}")
            visit(dependency, transport and transport_module(name), stack | {name}, visited, testing)

    visited = set()
    for name in ["QleisliKernel", "Main"]:
        if name not in sources:
            errors.append(f"missing kernel root: {name}")
        else:
            visit(name, name == "Main", set(), visited)
    reachable = {name for name, _ in visited}
    for name in sorted(sources.keys() - test_sources - reachable):
        errors.append(f"kernel module absent from root import/audit: {name}")
    audit = package / "Audit.lean"
    audit_imports = set()
    if not audit.is_file():
        errors.append("missing compiled kernel audit")
    else:
        audit_imports = set(lean_imports(audit.read_text(encoding="utf-8")))
        if not {"QleisliKernel", "Main"} <= audit_imports:
            errors.append("compiled audit must import both QleisliKernel and Main")
    tests = package / "Tests.lean"
    test_roots = {name for name in lean_imports(tests.read_text(encoding="utf-8"))
                  if test_module(name)} if tests.is_file() else set()
    if test_roots != {name for name in audit_imports if test_module(name)}:
        errors.append("Tests.lean and Audit.lean must import the same test-only roots")
    if test_sources and not test_roots:
        errors.append("test-only modules require explicit roots in Tests.lean and Audit.lean")
    test_visited = set()
    for name in sorted(test_roots):
        visit(name, False, set(), test_visited, testing=True)
    test_reachable = {name for name, _ in test_visited}
    for name in sorted(test_sources - test_reachable):
        errors.append(f"test-only module absent from test/audit roots: {name}")
    try:
        errors.extend(lake_config_errors(package))
        if (package / "lean-toolchain").read_text(encoding="utf-8").strip() != TOOLCHAIN:
            errors.append(f"executable kernel must use {TOOLCHAIN}")
        lock = json.loads((package / "lake-manifest.json").read_text(encoding="utf-8"))
        if lock.get("packages") != []:
            errors.append("executable kernel manifest must contain zero external packages")
    except (OSError, ValueError) as error:
        errors.append(f"kernel package metadata: {error}")
    # The separate complex reference models may use Mathlib, but must obey
    # the same direction of dependence: acceptance imports specification.
    for path in sorted((root / "lean/Qleisli/Semantics").rglob("*.lean")):
        for dependency in lean_imports(path.read_text(encoding="utf-8")):
            if not (dependency in {"Init", "Std", "Mathlib"} or
                    dependency.startswith(("Init.", "Std.", "Mathlib.",
                        "Qleisli.Semantics.", "QleisliKernel.Semantics."))):
                errors.append(f"complex reference semantics imports checker/transport: "
                              f"{path.relative_to(root)} -> {dependency}")
    return errors, len(sources)


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--root", type=Path, default=ROOT)
    args = parser.parse_args()
    errors, count = check_kernel(args.root)
    if errors:
        print("\n".join(errors), file=sys.stderr)
        return 1
    print(f"Checked {count} kernel/transport/test source modules; no external Lake dependencies.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
