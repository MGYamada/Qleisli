#!/usr/bin/env python3
"""Check the #278 historical native-capacity ledger against the test sources.

The ledger records facts only: each historical stress test, its exact ignore
reason, size witnesses from its body, the active small-size tests that exist
today, the remaining scope from the cutover README and the corresponding
maintainer-reviewed v0.3.3 disposition. This check runs no test. It
does not show that small tests are equivalent to the historical cases, it does
not authorize a maximum-size run and it cannot record a capacity or profile
decision. It is a bounded source scanner, not a Rust or Lean parser.

Besides #[test], lint and doc attributes, a historical test may carry only its
recorded ignore and an active test only the native-kernel gate, so neither can
be compiled out or inverted by cfg, cfg_attr or should_panic. Every block around
either must be an inline module marked at most #[cfg(test)], and its file may
carry only lint or doc inner attributes. The check does not follow `mod`
declarations in parent files or Cargo target settings. Size witnesses must occur
outside comments; literals count because several witnesses are fixture paths or
source text.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from functools import lru_cache
from pathlib import Path, PurePosixPath
import json
import re
import sys

sys.dont_write_bytecode = True
from check_docs import RUST_LITERAL, rust_code
from check_lean_kernel import lean_code

# Masking is a pure function of the text; reuse it for identical copies.
masked_lean = lru_cache(maxsize=4)(lean_code)

ROOT = Path(__file__).resolve().parents[1]
LEDGER = 'tests/fixtures/verification_v029/cutover/capacity-dispositions.json'
README = 'tests/fixtures/verification_v029/cutover/README.md'
ISSUE = 'https://github.com/MGYamada/Qleisli/issues/278'
FORMAT = 'qleisli.native-capacity-dispositions'
# The eleven tests exactly as issue #278 lists them. A renamed test keeps its
# issue name here; its ledger row maps that name to the current function.
ISSUE_TESTS = (
    'tests/native_raw.rs::many_live_wires_do_not_require_quadratic_duplicate_checks',
    'tests/native_raw.rs::many_branches_share_freshness_history_without_leaking_classical_scopes',
    'tests/function_evidence.rs::dependency_depth_and_expanded_execution_cost_are_bounded',
    'tests/interop.rs::export_has_independent_capacity_checks',
    'tests/review_v020.rs::long_source_trajectory_samples_with_the_original_cli_budget',
    'tests/review_v020.rs::long_identity_circuits_normalize_both_flat_and_compound_steps',
    'tests/review_v020.rs::many_receipts_round_trip_shared_source_without_repeated_storage_work',
    'tests/review_v020.rs::capacity_diagnostics_identify_the_declaration_and_exact_arithmetic_limit',
    'tests/source_snapshots.rs::full_256_specializations_survive_a_100kb_project_and_unrelated_comments',
    'tests/source_snapshots.rs::distinct_contract_pairs_and_static_providers_share_one_project_snapshot',
    'tests/review_v021.rs::large_inline_th_repetition_matches_the_same_independent_recurrence',
)
# Every ignore in these files, other than the native-kernel gate, needs a row.
SCANNED = tuple(sorted({name.split('::')[0] for name in ISSUE_TESTS}))
NATIVE_GATE = 'native-kernel gate: requires QLEISLI_KERNEL'
# In #278 order. These describe the checked boundary under the retained
# profile, never permission to rerun a stress test or a claim of recovery.
DISPOSITIONS = dict(zip(ISSUE_TESTS, (
    'bounded-owner-history', 'controlled-regression', 'bounded-graph-and-expansion',
    'controlled-regression', 'bounded-source-expansion', 'bounded-flat-work',
    'bounded-fresh-decisions', 'controlled-regression', 'bounded-source-expansion',
    'bounded-source-expansion', 'controlled-regression',
), strict=True))
TOP_FIELDS = {'format', 'version', 'issue', 'note', 'cases'}
TEXT_FIELDS = {'historical', 'issue_name', 'readme_case', 'dimensions',
               'ignore_reason', 'remaining_scope', 'disposition'}
CASE_FIELDS = TEXT_FIELDS | {'size_witnesses', 'active_coverage'}
README_HEADER = '| Historical case | Checked coverage | Remaining scope for #278 |'
UNCONDITIONAL = re.compile(r'#\[\s*ignore\s*(?:=\s*"([^"\\]*)"\s*)?\]\Z')
GATED = re.compile(r'#\[\s*cfg_attr\s*\(\s*not\s*\(\s*qleisli_native_tests\s*\)\s*,\s*'
                   r'ignore\s*=\s*"' + re.escape(NATIVE_GATE) + r'"\s*,?\s*\)\s*\]\Z')
QUALIFIERS = re.compile(r'(?:pub(?:\([^)]*\))?\s+)?(?:(?:const|async|unsafe|extern)\s+)*\Z')
IGNORE = re.compile(r'\bignore\b')
# Lint and doc attributes cannot skip, compile out or invert a test. They are
# matched after masking and removing whitespace, so literals are already blank.
HARMLESS = re.compile(r'#!?\[(?:(?:allow|warn|deny|forbid|expect)\([\w:,=]*\)'
                      r'|doc=(?:include_str!\(\))?)\]\Z')
INNER = re.compile(r'#\s*!\s*\[')
BLOCK_COMMENT = re.compile(r'/\*|\*/')
MODULE = re.compile(r'\bmod\s+[A-Za-z_]\w*\s*\Z')
INNER_ERROR = 'the file carries an inner attribute other than a lint or doc attribute'


def compact(code):
    return re.sub(r'\s+', '', code)


def matching_brace(code, start, pair='{}'):
    depth = 0
    for index in range(start, len(code)):
        if code[index] == pair[0]:
            depth += 1
        elif code[index] == pair[1]:
            depth -= 1
            if depth == 0:
                return index
    raise ValueError('unbalanced braces')


def without_comments(text):
    """Blank comments as rust_code does, but keep literals."""
    chunks, start = [], 0
    while match := RUST_LITERAL.search(text, start):
        end = match.end()
        if match[0] == '/*':
            depth = 1
            while depth and (comment := BLOCK_COMMENT.search(text, end)):
                depth += 1 if comment[0] == '/*' else -1
                end = comment.end()
            if depth:
                end = len(text)
        elif match[1] is not None:
            closing = text.find('"' + match[1], end)
            end = len(text) if closing == -1 else closing + len(match[1]) + 1
        span = text[match.start():end]
        chunks += [text[start:match.start()],
                   re.sub(r'[^\n]', ' ', span) if match[0].startswith('/') else span]
        start = end
    chunks.append(text[start:])
    return ''.join(chunks)


def enclosing_blocks(code, positions):
    """Map each position to the offsets of the open braces around it."""
    targets, found, stack, next_target = sorted(set(positions)), {}, [], 0
    for brace in re.finditer(r'[{}]', code):
        while next_target < len(targets) and targets[next_target] < brace.start():
            found[targets[next_target]] = tuple(stack)
            next_target += 1
        if brace[0] == '{':
            stack.append(brace.start())
        elif not stack:
            raise ValueError('unbalanced braces')
        else:
            stack.pop()
    if stack:
        raise ValueError('unbalanced braces')
    found.update((target, ()) for target in targets[next_target:])
    return found


def scope_errors(code, opens):
    """Require every enclosing block to be an inline module marked at most #[cfg(test)]."""
    errors = []
    for brace in opens:
        module = MODULE.search(code, max(0, brace - 300), brace)
        if module is None:
            errors.append('defined inside a block other than an inline module')
            continue
        head = QUALIFIERS.search(code, max(0, module.start() - 200), module.start())
        for start, end in attributes_before(code, head.start()):
            attribute = compact(code[start:end])
            if attribute != '#[cfg(test)]' and not HARMLESS.match(attribute):
                errors.append('an enclosing module carries an attribute other than #[cfg(test)]')
    return errors


def attributes_before(code, position):
    """Return the spans of the contiguous outer attributes ending at position.

    Whitespace may separate `#` and `[`. The walk stops at anything else,
    including an inner attribute, which rust_functions checks file-wide.
    """
    spans = []
    while True:
        end = position
        while end and code[end - 1].isspace():
            end -= 1
        if end == 0 or code[end - 1] != ']':
            return spans
        depth, index = 0, end - 1
        while index >= 0:
            if code[index] == ']':
                depth += 1
            elif code[index] == '[':
                depth -= 1
                if depth == 0:
                    break
            index -= 1
        start = index
        while start > 0 and code[start - 1].isspace():
            start -= 1
        if index < 1 or start < 1 or code[start - 1] != '#':
            return spans
        spans.insert(0, (start - 1, end))
        position = start - 1


def rust_functions(text):
    """Map each function name to its attributes, body and scope errors.

    Comments and literals are masked first, so prose and string examples cannot
    define a function, an attribute or an ignore. Masking keeps offsets. Every
    `ignore` token must belong to an attribute of a recognized function. Bodies
    keep literals but not comments.
    """
    code = rust_code(text)
    plain = without_comments(text)
    if rust_code(plain) != code:
        raise ValueError('comment masking disagrees with the shared Rust masking')
    inner = [compact(code[m.start():matching_brace(code, m.end() - 1, '[]') + 1])
             for m in INNER.finditer(code)]
    file_errors = [INNER_ERROR] if any(not HARMLESS.match(item) for item in inner) else []
    matches = list(re.finditer(r'\bfn\s+([A-Za-z_]\w*)', code))
    blocks = enclosing_blocks(code, [match.start() for match in matches])
    found = {}
    for match in matches:
        window = max(0, match.start() - 200)
        head = QUALIFIERS.search(code, window, match.start())
        spans = attributes_before(code, head.start())
        body = None
        depth = 0
        for index in range(match.end(), len(code)):
            if code[index] in '([':
                depth += 1
            elif code[index] in ')]':
                depth -= 1
            elif depth == 0 and code[index] == ';':
                break
            elif depth == 0 and code[index] == '{':
                body = plain[index:matching_brace(code, index) + 1]
                break
        found.setdefault(match[1], []).append({
            'attributes': [(text[a:b], code[a:b]) for a, b in spans],
            'body': body,
            'scope_errors': file_errors + scope_errors(code, blocks[match.start()]),
        })
    attributed = sum(len(IGNORE.findall(masked)) for items in found.values()
                     for item in items for _, masked in item['attributes'])
    if len(IGNORE.findall(code)) != attributed:
        raise ValueError('ignore outside a recognized function attribute')
    return found


def classify(attributes):
    """Classify test, unconditional ignore, native gate and other attributes.

    Lint and doc attributes are harmless. Any other attribute, such as cfg,
    should_panic or a cfg_attr other than the native gate, is listed in `other`.
    """
    result = dict(test=False, reasons=[], gated=0, ignore_errors=[], other=[])
    for original, masked in attributes:
        attribute = compact(masked)
        if attribute == '#[test]':
            result['test'] = True
        elif re.match(r'#\[ignore\b', attribute):
            match = UNCONDITIONAL.match(original)
            if match is None:
                result['ignore_errors'].append('unsupported ignore syntax')
            else:
                result['reasons'].append(match[1])
        elif IGNORE.search(masked):
            if GATED.match(original):
                result['gated'] += 1
            else:
                result['ignore_errors'].append('conditional ignore other than the native-kernel gate')
        elif not HARMLESS.match(attribute):
            result['other'].append(attribute)
    return result


def checked_path(name, suffix):
    path, separator, item = name.partition('::')
    pure = PurePosixPath(path)
    if (not separator or pure.is_absolute() or '..' in pure.parts or pure.suffix != suffix
            or not item):
        raise ValueError(f'{name}: expected a repository path{suffix}::name')
    return path, item


def one_function(sources, name):
    path, function = checked_path(name, '.rs')
    if not re.fullmatch(r'[A-Za-z_]\w*', function):
        raise ValueError(f'{name}: malformed function name')
    items = sources(path).get(function, [])
    if len(items) != 1:
        raise ValueError(f'{name}: expected one definition, found {len(items)}')
    return items[0]


def lean_block(root, name):
    path, namespace = checked_path(name, '.lean')
    code = masked_lean((root / path).read_text())
    word = re.escape(namespace)
    opens = [m.end() for m in re.finditer(r'^namespace\s+' + word + r'[ \t]*$', code, re.M)]
    ends = [m.start() for m in re.finditer(r'^end\s+' + word + r'[ \t]*$', code, re.M)]
    if len(opens) != 1 or len(ends) != 1 or ends[0] < opens[0]:
        raise ValueError(f'{name}: expected one namespace block')
    if not re.search(r'^#guard\b', code[opens[0]:ends[0]], re.M):
        raise ValueError(f'{name}: namespace block has no #guard')


def readme_rows(text):
    lines = text.splitlines()
    if lines.count(README_HEADER) != 1:
        raise ValueError('README: expected one historical-case table')
    start = lines.index(README_HEADER) + 1
    if start >= len(lines) or lines[start] != '| --- | --- | --- |':
        raise ValueError('README: malformed historical-case table')
    rows = {}
    for line in lines[start + 1:]:
        if not line.startswith('|'):
            break
        cells = [cell.strip() for cell in line.strip().strip('|').split('|')]
        if len(cells) != 3 or not cells[0] or cells[0] in rows:
            raise ValueError('README: malformed or duplicate historical-case row')
        rows[cells[0]] = cells[2]
    return rows


def text_list(value, name):
    if not isinstance(value, list) or not value or not all(
            isinstance(item, str) and item for item in value) or len(set(value)) != len(value):
        raise ValueError(f'{name}: expected a nonempty list of distinct nonempty strings')
    return value


def check_case(root, sources, case, historical, readme):
    name = case['historical']
    path, _ = checked_path(name, '.rs')
    issue_path, issue_function = checked_path(case['issue_name'], '.rs')
    if path != issue_path:
        raise ValueError('historical test moved to another file')
    if name != case['issue_name'] and issue_function in sources(path):
        raise ValueError('the issue name still exists; map it to itself')
    if case['disposition'] != DISPOSITIONS[case['issue_name']]:
        raise ValueError('disposition is not a recorded status for this case')
    if readme[case['readme_case']] != case['remaining_scope']:
        raise ValueError('remaining scope differs from the README')
    item = one_function(sources, name)
    kind = classify(item['attributes'])
    if (not kind['test'] or kind['ignore_errors'] or kind['gated'] or kind['other']
            or len(kind['reasons']) != 1):
        raise ValueError('must be a test with exactly one unconditional ignore '
                         'and otherwise only lint or doc attributes')
    if item['scope_errors']:
        raise ValueError('; '.join(item['scope_errors']))
    if kind['reasons'][0] != case['ignore_reason'] or '#278' not in kind['reasons'][0]:
        raise ValueError('ignore reason differs from the ledger or omits #278')
    for witness in text_list(case['size_witnesses'], 'size_witnesses'):
        if witness not in (item['body'] or ''):
            raise ValueError(f'size witness {witness!r} is absent from the body')
    for active in text_list(case['active_coverage'], 'active_coverage'):
        if active in historical:
            raise ValueError(f'{active}: a historical test is not active coverage')
        if active.partition('::')[0].endswith('.lean'):
            lean_block(root, active)
            continue
        item = one_function(sources, active)
        kind = classify(item['attributes'])
        if (not kind['test'] or kind['reasons'] or kind['ignore_errors'] or kind['other']
                or kind['gated'] > 1):
            raise ValueError(f'{active}: not an active test (only the native-kernel gate, '
                             'lint and doc attributes are allowed)')
        if item['scope_errors']:
            raise ValueError(f'{active}: ' + '; '.join(item['scope_errors']))


def check(root=ROOT, data=None):
    errors = []
    cache = {}

    def sources(path):
        if path not in cache:
            cache[path] = rust_functions((root / path).read_text())
        return cache[path]

    try:
        if data is None:
            data = json.loads((root / LEDGER).read_text())
        if not isinstance(data, dict) or set(data) != TOP_FIELDS:
            raise ValueError('ledger: unexpected top-level fields')
        if (data['format'], data['version'], data['issue']) != (FORMAT, 1, ISSUE) or isinstance(
                data['version'], bool):
            raise ValueError('ledger: unknown format, version or issue')
        if not isinstance(data['note'], str) or not data['note'] or not isinstance(data['cases'], list):
            raise ValueError('ledger: malformed note or cases')
        cases = data['cases']
        for case in cases:
            if not isinstance(case, dict) or set(case) != CASE_FIELDS:
                raise ValueError('ledger: unexpected case fields')
            if not all(isinstance(case[key], str) and case[key] for key in TEXT_FIELDS):
                raise ValueError('ledger: empty or non-string case field')
        names = [case['historical'] for case in cases]
        if sorted(case['issue_name'] for case in cases) != sorted(ISSUE_TESTS):
            raise ValueError('ledger: rows must cover exactly the eleven #278 tests')
        if len(set(names)) != len(names):
            raise ValueError('ledger: duplicate historical test')
        readme = readme_rows((root / README).read_text())
        if sorted(case['readme_case'] for case in cases) != sorted(readme):
            raise ValueError('ledger: README historical-case rows differ from the ledger')
        historical = set(names)
        for case in cases:
            try:
                check_case(root, sources, case, historical, readme)
            except (ValueError, OSError, UnicodeDecodeError) as error:
                errors.append(f'{case["historical"]}: {error}')
        for path in SCANNED:
            for function, items in sources(path).items():
                for item in items:
                    kind = classify(item['attributes'])
                    if (kind['reasons'] or kind['ignore_errors']) and f'{path}::{function}' not in historical:
                        errors.append(f'{path}::{function}: ignored without a #278 ledger row')
    except (ValueError, KeyError, TypeError, OSError, UnicodeDecodeError) as error:
        errors.append(str(error))
    return errors


def main():
    errors = check()
    if errors:
        for error in errors:
            print(error, file=sys.stderr)
        return 1
    print(f'#278 capacity ledger: {len(ISSUE_TESTS)} historical tests keep one recorded '
          'ignore; the listed small-size tests carry no ignore beyond the native-kernel gate '
          'and no cfg or should_panic in their source files. Each disposition matches '
          'the reviewed v0.3.3 profile.')
    return 0


if __name__ == '__main__':
    raise SystemExit(main())
