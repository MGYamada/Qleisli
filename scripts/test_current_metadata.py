"""Canonical line-oriented current views; no historical source or command execution.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import contextlib
import gzip
import io
import json
import lzma
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import current_metadata as metadata


def tagged(item):
    """Type-exact JSON value including object member order."""
    if isinstance(item, dict):
        return ('object', tuple((key, tagged(child)) for key, child in item.items()))
    if isinstance(item, list):
        return ('array', tuple(tagged(child) for child in item))
    return (type(item).__name__, item)


class Layout(unittest.TestCase):
    def test_sections_put_each_entry_on_its_own_line_and_small_rows_stay_compact(self):
        long = 'x' * 500
        value = {'format': 'row format', 'rows': [
            {'b': 2, 'a': [True, None, 'ζ']},
            {'long': long, 'nested': {'z': 0, 'a': False}},
        ], 'table': {'b/y': 'digest-2', 'a/x': 'digest-1'}, 'empty': {}, 'none': []}
        expected = ('{\n  "format": "row format",\n  "rows": [\n'
                    '    {"b":2,"a":[true,null,"ζ"]},\n'
                    '    {\n'
                    '      "long": "' + long + '",\n'
                    '      "nested": {"z":0,"a":false}\n'
                    '    }\n'
                    '  ],\n'
                    '  "table": {\n    "b/y": "digest-2",\n    "a/x": "digest-1"\n  },\n'
                    '  "empty": {},\n  "none": []\n}\n')
        self.assertEqual(metadata.render(value), expected)
        self.assertEqual(metadata.render(json.loads(expected)), expected)

    def test_large_nested_containers_explode_recursively_and_never_split_strings(self):
        value = {'rows': [{'id': 'r', 'bindings': [{'path': 'p' * 300, 'markers': ['m' * 100] * 3}],
                           'text': 'y' * 600}]}
        actual = metadata.render(value)
        self.assertEqual(actual.splitlines(), [
            '{', '  "rows": [', '    {', '      "id": "r",', '      "bindings": [', '        {',
            '          "path": "' + 'p' * 300 + '",',
            '          "markers": ["' + '","'.join(['m' * 100] * 3) + '"]',
            '        }', '      ],', '      "text": "' + 'y' * 600 + '"', '    }', '  ]', '}'])
        self.assertEqual(tagged(json.loads(actual)), tagged(value))

    def test_compact_limit_counts_utf8_bytes(self):
        # 170 characters but 510 UTF-8 bytes: the row cannot stay compact.
        value = {'rows': [{'text': '雪' * 170, 'tail': 0}, {'text': '雪' * 150, 'tail': 0}]}
        lines = metadata.render(value).splitlines()
        self.assertIn('      "text": "' + '雪' * 170 + '",', lines)
        self.assertIn('    {"text":"' + '雪' * 150 + '","tail":0}', lines)

    def test_inventory_source_rows_stay_on_one_line_whatever_their_length(self):
        row = {'path': 'src/a.rs', 'sha256': '0' * 64, 'group': 'g',
               'surface': {'functions': ['pub fn f' + str(i) + '()' for i in range(80)]}}
        value = {'sources': [row], 'other': {'sources': [{'long': 'y' * 600, 'value': 1}]}}
        lines = metadata.render(value).splitlines()
        self.assertIn('    ' + json.dumps(row, separators=(',', ':')), lines)
        self.assertNotIn(json.dumps(value['other']['sources'][0], separators=(',', ':')), '\n'.join(lines))

    def test_rendering_keeps_json_kinds_escapes_and_member_order(self):
        value = {'kinds': {'object': {}, 'array': [], 'bool': False, 'integer': 0, 'float': 0.25,
                           'null': None, 'text': '[\\"a\\", true]\n\t雪 \\u03b6'},
                 'z': 1, 'a': 2}
        actual = metadata.render(value)
        self.assertEqual(tagged(json.loads(actual)), tagged(value))
        self.assertIn('雪', actual)
        self.assertTrue(actual.endswith('}\n') and not actual.endswith('\n\n'))
        self.assertFalse(any(line != line.rstrip() for line in actual.splitlines()))


class Order(unittest.TestCase):
    def inventory(self, paths, pinned=('a', 'b')):
        return {'sources': [{'path': path, 'sha256': '0' * 64} for path in paths],
                'corpus': {'pinned_files': {name: '1' * 64 for name in pinned}},
                'comparison': {'pinned_files': {name: '2' * 64 for name in pinned}}}

    def test_inventory_sources_and_pinned_tables_must_be_sorted(self):
        self.assertIsNone(metadata.order_error(metadata.INVENTORY, self.inventory(['a/b', 'a/c', 'b'])))
        cases = {
            'strictly sorted by path': self.inventory(['b', 'a']),
            'strictly sorted': self.inventory(['a', 'a']),
            'need a string path': {'sources': [{'path': 1}]},
            'corpus.pinned_files keys must be sorted': {'corpus': {'pinned_files': {'b': '', 'a': ''}}},
            'comparison.pinned_files keys must be sorted': {'comparison': {'pinned_files': {'b': '', 'a': ''}}},
            'must be an object': {'comparison': {'pinned_files': []}},
        }
        for message, value in cases.items():
            with self.subTest(message=message):
                self.assertIn(message, metadata.order_error(metadata.INVENTORY, value))
                with self.assertRaisesRegex(ValueError, 'noncanonical current metadata order'):
                    metadata.encode_json(metadata.INVENTORY, value)

    def test_coverage_and_absent_collections_carry_no_order_rule(self):
        self.assertIsNone(metadata.order_error(metadata.COVERAGE, self.inventory(['b', 'a'], ('b', 'a'))))
        self.assertIsNone(metadata.order_error(metadata.INVENTORY, {'groups': [{'id': 'b'}, {'id': 'a'}]}))
        with self.assertRaisesRegex(ValueError, 'unsupported'):
            metadata.order_error(metadata.INVENTORY + '.xz', {})

    def test_canonical_order_sorts_a_copy_and_changes_nothing_else(self):
        value = self.inventory(['c', 'a', 'b'], ('z', 'y'))
        value['sources'][0]['z_first'] = True
        before = json.dumps(value)
        sorted_value = metadata.canonical_order(metadata.INVENTORY, value)
        self.assertEqual(json.dumps(value), before)
        self.assertEqual([row['path'] for row in sorted_value['sources']], ['a', 'b', 'c'])
        self.assertEqual(list(sorted_value['corpus']['pinned_files']), ['y', 'z'])
        self.assertEqual(sorted_value['sources'], sorted(value['sources'], key=lambda row: row['path']))
        self.assertEqual(sorted_value['sources'][2], value['sources'][0])
        for section in ('corpus', 'comparison'):  # objects compare without member order
            self.assertEqual(sorted_value[section], value[section])
        self.assertIsNone(metadata.order_error(metadata.INVENTORY, sorted_value))


class Codec(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.value = {'z': [False, 0, None], 'a': '雪\n"quoted"', 'rows': [{'b': 1, 'a': [True]}]}

    def store(self, relative, stored):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(stored)
        return path

    def test_both_explicit_current_paths_round_trip_exact_text_kinds_and_order(self):
        self.assertEqual(metadata.MAX_BYTES, 16 * 1024 * 1024)
        self.assertEqual(metadata.CURRENT_PATHS, {
            'tests/fixtures/verification_v022/inventory.json',
            'tests/fixtures/verification_v029/coverage.json'})
        self.assertEqual(metadata.RETIRED_PATHS, {
            'tests/fixtures/verification_v022/inventory.json.gz': metadata.INVENTORY,
            'tests/fixtures/verification_v022/inventory.json.xz': metadata.INVENTORY,
            'tests/fixtures/verification_v029/coverage.json.gz': metadata.COVERAGE,
            'tests/fixtures/verification_v029/coverage.json.xz': metadata.COVERAGE})
        for relative in (metadata.INVENTORY, metadata.COVERAGE):
            with self.subTest(relative=relative):
                stored = metadata.encode_json(relative, self.value)
                self.assertEqual(stored, metadata.render(self.value).encode('utf-8'))
                (self.root / relative).parent.mkdir(parents=True)
                self.assertEqual(tagged(metadata.decode_bytes(relative, stored)), tagged(self.value))
                metadata.write_json(self.root, relative, self.value)
                self.assertEqual((self.root / relative).read_bytes(), stored)
                self.assertEqual(metadata.read_bytes(self.root, relative), stored)
                self.assertEqual(tagged(metadata.read_json(self.root, relative)), tagged(self.value))

    def test_retired_and_unknown_paths_are_not_auto_detected(self):
        stored = metadata.encode_json(metadata.INVENTORY, self.value)
        for name in (*metadata.RETIRED_PATHS, 'tests/fixtures/history/inventory.json',
                     metadata.INVENTORY + '.bak'):
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'unsupported'):
                metadata.decode_bytes(name, stored)
            with self.subTest(name=name), self.assertRaisesRegex(ValueError, 'unsupported'):
                metadata.encode_json(name, self.value)

    def test_only_the_canonical_text_of_a_json_object_is_accepted(self):
        stored = metadata.encode_json(metadata.INVENTORY, self.value)
        noncanonical = (
            stored[:-1], stored + b'\n', stored.replace(b'\n', b'\r\n'),
            json.dumps(self.value, ensure_ascii=False).encode() + b'\n',
            json.dumps(self.value).encode() + b'\n',  # escaped non-ASCII
            stored.replace(b'"z": ', b'"z" : '), stored.replace(b'{"b":1,"a":[true]}', b'{"b": 1, "a": [true]}'),
            stored.replace(b'{"b":1,"a":[true]}', b'{\n      "b": 1,\n      "a": [true]\n    }'),
            b' ' + stored,
        )
        for raw in noncanonical:
            with self.subTest(raw=raw[:24]), self.assertRaisesRegex(ValueError, 'noncanonical'):
                metadata.decode_bytes(metadata.INVENTORY, raw)
        invalid = (b'\xef\xbb\xbf' + stored, b'\xff', b'{', b'[]\n', b'false\n', b'{"same": 1, "same": 2}\n',
                   b'{\n  "nested": {"same":1,"same":2}\n}\n',
                   lzma.compress(stored, format=lzma.FORMAT_XZ), gzip.compress(stored, mtime=0))
        for raw in invalid:
            with self.subTest(raw=raw[:12]), self.assertRaises(ValueError):
                metadata.decode_bytes(metadata.INVENTORY, raw)
        with self.assertRaisesRegex(ValueError, 'JSON object'):
            metadata.encode_json(metadata.INVENTORY, [])
        unsorted = metadata.render({'sources': [{'path': 'b'}, {'path': 'a'}]}).encode()
        with self.assertRaisesRegex(ValueError, 'strictly sorted'):
            metadata.decode_bytes(metadata.INVENTORY, unsorted)
        self.assertEqual(metadata.decode_bytes(metadata.COVERAGE, unsorted), json.loads(unsorted))

    def test_stored_size_is_bounded_before_parsing_and_after_rendering(self):
        stored = metadata.encode_json(metadata.INVENTORY, self.value)
        with patch.object(metadata, 'MAX_BYTES', len(stored) - 1), \
             patch.object(metadata, 'json_object') as parsed, \
             self.assertRaisesRegex(ValueError, 'stored size'):
            metadata.decode_bytes(metadata.INVENTORY, stored)
        parsed.assert_not_called()
        with patch.object(metadata, 'MAX_BYTES', len(stored) - 1), \
             self.assertRaisesRegex(ValueError, 'exceeds capacity'):
            metadata.encode_json(metadata.INVENTORY, self.value)
        path = self.store(metadata.INVENTORY, stored)
        with patch.object(metadata, 'MAX_BYTES', 8), \
             patch.object(Path, 'open', wraps=path.open), \
             self.assertRaisesRegex(ValueError, 'stored size'):
            metadata.read_bytes(self.root, metadata.INVENTORY)

    def test_retired_siblings_symlinks_and_nonregular_views_refuse_read_and_write(self):
        stored = metadata.encode_json(metadata.INVENTORY, self.value)
        path = self.store(metadata.INVENTORY, stored)
        for name in metadata.obsolete_paths(metadata.INVENTORY):
            other = self.root / name
            for linked in (False, True):
                with self.subTest(name=name, linked=linked):
                    if linked:
                        other.symlink_to(self.root / 'missing-old-view')
                    else:
                        other.write_bytes(b'old compressed view')
                    with self.assertRaisesRegex(ValueError, 'retired compressed duplicate'):
                        metadata.read_bytes(self.root, metadata.INVENTORY)
                    with self.assertRaisesRegex(ValueError, 'retired compressed duplicate'):
                        metadata.write_json(self.root, metadata.INVENTORY, {'other': 1})
                    self.assertEqual(path.read_bytes(), stored)
                    other.unlink()
        path.unlink()
        target = self.root / 'other.json'
        target.write_bytes(stored)
        path.symlink_to(target)
        with self.assertRaisesRegex(ValueError, 'linked'):
            metadata.read_bytes(self.root, metadata.INVENTORY)
        with self.assertRaisesRegex(ValueError, 'linked'):
            metadata.write_json(self.root, metadata.INVENTORY, {'other': 1})
        self.assertEqual(target.read_bytes(), stored)
        path.unlink()
        path.mkdir()
        with self.assertRaisesRegex(ValueError, 'regular file'):
            metadata.read_json(self.root, metadata.INVENTORY)


class CommandLine(unittest.TestCase):
    def run_main(self, *args):
        stderr = io.StringIO()
        with contextlib.redirect_stderr(stderr):
            code = metadata.main(list(args))
        return code, stderr.getvalue()

    def test_check_reports_noncanonical_views_and_write_normalizes_them(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            inventory = {'format': 'f', 'sources': [{'path': 'b', 'sha256': '1'}, {'path': 'a', 'sha256': '2'}],
                         'comparison': {'pinned_files': {'y': '3', 'x': '4'}}}
            coverage = {'groups': [{'id': 'b'}, {'id': 'a'}], 'surface_sha256': '5'}
            for relative, value in ((metadata.INVENTORY, inventory), (metadata.COVERAGE, coverage)):
                (root / relative).parent.mkdir(parents=True)
                (root / relative).write_text(json.dumps(value, indent=2) + '\n')
            code, errors = self.run_main('--root', str(root))
            self.assertEqual(code, 1)
            self.assertIn('--write', errors)
            self.assertEqual(sum(name in errors for name in metadata.CURRENT_PATHS), 2)
            self.assertEqual(self.run_main('--root', str(root), '--write'), (0, ''))
            self.assertEqual(self.run_main('--root', str(root)), (0, ''))
            written = metadata.read_json(root, metadata.INVENTORY)
            self.assertEqual(tagged(written), tagged(metadata.canonical_order(metadata.INVENTORY, inventory)))
            self.assertEqual(written['sources'], sorted(inventory['sources'], key=lambda row: row['path']))
            self.assertEqual(written['comparison'], inventory['comparison'])
            self.assertEqual([row['path'] for row in written['sources']], ['a', 'b'])
            self.assertEqual(list(written['comparison']['pinned_files']), ['x', 'y'])
            self.assertEqual(tagged(metadata.read_json(root, metadata.COVERAGE)), tagged(coverage))
            (root / metadata.COVERAGE).write_text('{"same": 1, "same": 2}\n')
            code, errors = self.run_main('--root', str(root), '--write')
            self.assertEqual(code, 1)
            self.assertIn('duplicate', errors)

    def test_repository_views_are_canonical(self):
        self.assertEqual(self.run_main('--root', str(metadata.ROOT)), (0, ''))


if __name__ == '__main__':
    unittest.main()
