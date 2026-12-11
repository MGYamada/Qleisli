"""Canonical line-oriented JSON for the two mutable current metadata views.

The VM-22 inventory and the VM-29 coverage are plain UTF-8 JSON with one entry
per line, so independent re-pins merge in Git and their diffs stay readable.
Exactly one text is accepted for each JSON value: `render` fixes the layout and
`order_error` fixes the order of the collections listed in SORTED_ROWS and
SORTED_KEYS. Readers refuse any other bytes; there is no fallback to the former
compressed containers, which remain in Git history and released records.

This codec grants no review, acceptance or historical-evidence authority. Schema,
source hashes, surface identity and all protected comparisons stay in consumers.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import copy
import json
import os
from pathlib import Path
import stat
import sys

ROOT = Path(__file__).resolve().parent.parent
INVENTORY = 'tests/fixtures/verification_v022/inventory.json'
COVERAGE = 'tests/fixtures/verification_v029/coverage.json'
CURRENT_PATHS = frozenset((INVENTORY, COVERAGE))
# Former single-member gzip and CRC64 XZ containers of the same views. A sibling
# next to a current view refuses; released records may still name the XZ path.
RETIRED_PATHS = {path + suffix: path for path in sorted(CURRENT_PATHS) for suffix in ('.gz', '.xz')}
MAX_BYTES = 16 * 1024 * 1024
# A nested container whose compact form fits stays on one line.
LINE_BYTES = 480
# (location, field): rows strictly increasing by that string field.
SORTED_ROWS = {INVENTORY: ((('sources',), 'path'),)}
# Locations of path -> digest tables whose keys are sorted.
SORTED_KEYS = {INVENTORY: (('corpus', 'pinned_files'), ('comparison', 'pinned_files'))}
FIX = 'run python3 scripts/current_metadata.py --write and review the diff'


def current_path(root, relative):
    if relative not in CURRENT_PATHS:
        raise ValueError('unsupported current metadata path')
    return Path(root) / relative


def obsolete_paths(relative):
    current_path('.', relative)
    return tuple(name for name, current in RETIRED_PATHS.items() if current == relative)


def unique_object(pairs):
    value = {}
    for key, item in pairs:
        if key in value:
            raise ValueError('duplicate current metadata JSON key')
        value[key] = item
    return value


def json_object(text):
    if type(text) is bytes:
        text = text.decode('utf-8')
    value = json.loads(text, object_pairs_hook=unique_object)
    if not isinstance(value, dict):
        raise ValueError('current metadata must contain a JSON object')
    return value


def render(value):
    """One entry per line; the same value always gives the same text.

    The top-level object and its sections put each member on its own line.
    Deeper containers stay compact when their compact UTF-8 form has at most
    LINE_BYTES bytes, and otherwise put each child on its own line, recursively.
    Each inventory source row is one line, whatever its length. JSON strings are
    never split, and the order of object members and array items is kept.
    """
    def item(node, path, depth):
        compact = json.dumps(node, ensure_ascii=False, separators=(',', ':'))
        if not isinstance(node, (dict, list)) or not node:
            return compact
        source_row = len(path) == 2 and path[0] == 'sources'
        if source_row or (depth >= 2 and len(compact.encode('utf-8')) <= LINE_BYTES):
            return compact
        indent = '  ' * (depth + 1)
        if isinstance(node, dict):
            rows = [indent + json.dumps(key, ensure_ascii=False) + ': ' + item(child, path + (key,), depth + 1)
                    for key, child in node.items()]
            opening, closing = '{', '}'
        else:
            rows = [indent + item(child, path + (index,), depth + 1) for index, child in enumerate(node)]
            opening, closing = '[', ']'
        return opening + '\n' + ',\n'.join(rows) + '\n' + '  ' * depth + closing
    return item(value, (), 0) + '\n'


def _located(value, keys):
    for key in keys:
        if not isinstance(value, dict) or key not in value:
            return None
        value = value[key]
    return value


def order_error(relative, value):
    """Describe the first collection out of canonical order, or return None."""
    current_path('.', relative)
    for keys, field in SORTED_ROWS.get(relative, ()):
        rows = _located(value, keys)
        if rows is None:
            continue
        name = '.'.join(keys)
        if not isinstance(rows, list) or not all(isinstance(row, dict) and type(row.get(field)) is str
                                                 for row in rows):
            return f'{name} rows need a string {field}'
        for before, after in zip(rows, rows[1:]):
            if not before[field] < after[field]:
                return f'{name} must be strictly sorted by {field}: {after[field]!r} after {before[field]!r}'
    for keys in SORTED_KEYS.get(relative, ()):
        table = _located(value, keys)
        if table is None:
            continue
        name = '.'.join(keys)
        if not isinstance(table, dict):
            return f'{name} must be an object'
        if list(table) != sorted(table):
            return f'{name} keys must be sorted'
    return None


def canonical_order(relative, value):
    """Return a copy with the sorted collections in canonical order."""
    current_path('.', relative)
    value = copy.deepcopy(value)
    for keys, field in SORTED_ROWS.get(relative, ()):
        rows = _located(value, keys)
        if isinstance(rows, list) and all(isinstance(row, dict) and type(row.get(field)) is str for row in rows):
            rows.sort(key=lambda row: row[field])
    for keys in SORTED_KEYS.get(relative, ()):
        parent = _located(value, keys[:-1])
        if isinstance(parent, dict) and isinstance(parent.get(keys[-1]), dict):
            parent[keys[-1]] = dict(sorted(parent[keys[-1]].items()))
    return value


def encode_json(relative, value):
    current_path('.', relative)
    if not isinstance(value, dict):
        raise ValueError('current metadata must contain a JSON object')
    error = order_error(relative, value)
    if error:
        raise ValueError(f'noncanonical current metadata order in {relative}: {error}')
    stored = render(value).encode('utf-8')
    if len(stored) > MAX_BYTES:
        raise ValueError('current metadata size exceeds capacity')
    return stored


def decode_bytes(relative, stored):
    """Bounded strict JSON object whose bytes are exactly its canonical text."""
    current_path('.', relative)
    if type(stored) is not bytes or len(stored) > MAX_BYTES:
        raise ValueError('invalid current metadata stored size')
    value = json_object(stored)
    error = order_error(relative, value)
    if error:
        raise ValueError(f'noncanonical current metadata order in {relative}: {error}; {FIX}')
    if stored != render(value).encode('utf-8'):
        raise ValueError(f'noncanonical current metadata layout in {relative}; {FIX}')
    return value


def reject_duplicate_or_link(root, relative):
    path = current_path(root, relative)
    obsolete = [Path(root) / name for name in obsolete_paths(relative)]
    if path.is_symlink() or any(other.exists() or other.is_symlink() for other in obsolete):
        raise ValueError('linked current metadata or retired compressed duplicate')
    return path


def stored_bytes(root, relative):
    """Regular-file bytes, bounded, without the canonical check (for --write)."""
    path = reject_duplicate_or_link(root, relative)
    if not path.is_file():
        raise ValueError('current metadata must be a regular file')
    with path.open('rb') as stream:
        if not stat.S_ISREG(os.fstat(stream.fileno()).st_mode):
            raise ValueError('current metadata must be a regular file')
        stored = stream.read(MAX_BYTES + 1)
    if len(stored) > MAX_BYTES:
        raise ValueError('invalid current metadata stored size')
    return stored


def read_bytes(root, relative):
    stored = stored_bytes(root, relative)
    decode_bytes(relative, stored)
    return stored


def read_json(root, relative):
    return decode_bytes(relative, stored_bytes(root, relative))


def write_json(root, relative, value):
    path = reject_duplicate_or_link(root, relative)
    path.write_bytes(encode_json(relative, value))


def main(argv=None):
    parser = argparse.ArgumentParser(description='Check, or rewrite in canonical text, the VM-22 inventory and VM-29 coverage.')
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--write', action='store_true',
                        help='sort the ordered collections and rewrite the layout; data is otherwise unchanged')
    args = parser.parse_args(argv)
    status = 0
    for relative in sorted(CURRENT_PATHS):
        try:
            if args.write:
                value = json_object(stored_bytes(args.root, relative))
                write_json(args.root, relative, canonical_order(relative, value))
            else:
                read_json(args.root, relative)
        except (ValueError, OSError) as error:
            print(f'{relative}: {error}', file=sys.stderr)
            status = 1
    return status


if __name__ == '__main__':
    raise SystemExit(main())
