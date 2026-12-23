"""Preserve line positions for the two textual coverage reports.

This helper serves source inventory and coverage mutations only. It has no
role in the kernel source, compiled-declaration or release build audits.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from collections import deque
import re

from check_docs import LEAN_NAME

RAW_START = re.compile(r'r(#*)"')
CHAR_LITERAL = re.compile(r"'(?:\\(?:x[\da-fA-F]{2}|u[\da-fA-F]{4}|.)|[^'\\])'", re.DOTALL)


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
    """Mask comments and ordinary literals while preserving declaration lines."""
    result = list(text)

    def mask(start, end):
        for index in range(start, end):
            if result[index] != "\n":
                result[index] = " "

    # Each interpolated string alternates between its literal text (depth 0)
    # and a Lean expression (positive brace depth). Expressions can contain
    # other interpolations. Retain interpolation text as in the coverage baselines.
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
                # A quoted identifier may itself contain tokens
                # that would start a string or comment outside the identifier.
                plain = re.sub(r"«([^»]*)»", r"\1", name[0])
                result[start:index] = (" " + plain).ljust(index - start)
            continue
        elif text[index] == "«":
            raise ValueError("unterminated identifier escape")
        elif text[index] == '"' and (
            (tokens[-1] == "s!" and (len(tokens) < 2 or tokens[-2] != "."))
            or groups[-1] or contextual_string(tokens)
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
