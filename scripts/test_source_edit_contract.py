"""Independent byte-level examples for the source edit contract.

The caller supplies a captured regular file. This test oracle neither opens
an edit's path nor decides whether a lint rule justifies the proposed edit.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
import json
from pathlib import Path, PureWindowsPath
import re
import unittest


ROOT = Path(__file__).resolve().parents[1]
CASES = ROOT / "tests/fixtures/source_edit_v1/cases.json"
FIELDS = {"format", "version", "path", "source_sha256", "start", "end",
          "replacement", "applicability"}


def unique(pairs):
    result = dict(pairs)
    if len(result) != len(pairs):
        raise ValueError("duplicate field")
    return result


def preview(path, source, edits):
    raw = source.encode("utf-8")
    digest = "sha256:" + hashlib.sha256(raw).hexdigest()
    if (not edits or not path.endswith(".qli") or PureWindowsPath(path).drive
            or "\\" in path or "\0" in path
            or any(part in {"", ".", ".."} for part in path.split("/"))):
        return None
    spans = []
    for edit in edits:
        if (type(edit) is not dict or set(edit) != FIELDS
                or edit["format"] != "qleisli.source-edit"
                or type(edit["version"]) is not int or edit["version"] != 1
                or edit["applicability"] != "machine_applicable"
                or edit["source_sha256"] != digest or edit["path"] != path
                or type(edit["replacement"]) is not str):
            return None
        start, end = edit["start"], edit["end"]
        if (type(start) is not int or type(end) is not int
                or not 0 <= start < end <= len(raw)):
            return None
        for offset in (start, end):
            if (0 < offset < len(raw)
                    and (raw[offset] & 0xC0 == 0x80
                         or raw[offset - 1:offset + 1] == b"\r\n")):
                return None
        try:
            spans.append((start, end, edit["replacement"].encode("utf-8")))
        except UnicodeEncodeError:
            return None
    result = bytearray()
    previous = 0
    for start, end, replacement in sorted(spans):
        if start < previous:
            return None
        result.extend(raw[previous:start])
        result.extend(replacement)
        previous = end
    return (result + raw[previous:]).decode("utf-8")


class SourceEditContract(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = json.loads(CASES.read_bytes(), object_pairs_hook=unique)
        cls.example = cls.rows[0]

    def test_shared_examples(self):
        self.assertEqual(len({row["name"] for row in self.rows}), 16)
        self.assertEqual(sum(row["expected"] is not None for row in self.rows), 3)
        for row in self.rows:
            with self.subTest(name=row["name"]):
                self.assertEqual(preview(row["path"], row["source"], row["edits"]),
                                 row["expected"])

    def test_book_example_names_the_exact_original_bytes(self):
        book = (ROOT / "docs/src/reference/diagnostics.md").read_text(encoding="utf-8")
        section = book.split("## Source-bound edits\n")[1].split("\n## ")[0]
        source, edit = re.findall(r"```(?:text|json)\n(.*?)\n```", section, re.S)
        self.assertEqual(source, self.example["source"])
        self.assertEqual(json.loads(edit, object_pairs_hook=unique), self.example["edits"][0])

    def test_reject_unsafe_names_even_when_the_capture_label_matches(self):
        for path in ["/abs.qli", "D:/src/a.qli", "D:a.qli", "a\\b.qli", "src/../a.qli",
                     "./a.qli", "src//a.qli", "a\0b.qli", "src/a.txt"]:
            with self.subTest(path=path):
                edit = dict(self.example["edits"][0], path=path)
                self.assertIsNone(preview(path, self.example["source"], [edit]))

    def test_closed_record_and_scalar_types(self):
        with self.assertRaises(ValueError):
            json.loads('{"start":0,"start":1}', object_pairs_hook=unique)
        original = self.example["edits"][0]
        invalid = [{k: v for k, v in original.items() if k != field} for field in FIELDS]
        for key, value in (("start", False), ("start", -1), ("end", 1.0),
                           ("version", True), ("version", 1.0), ("replacement", None),
                           ("replacement", "\ud800"), ("applicability", "maybe"),
                           ("format", "other"), ("source_sha256", original["source_sha256"].upper())):
            invalid.append(dict(original, **{key: value}))
        for edit in invalid:
            with self.subTest(edit=edit):
                self.assertIsNone(preview(self.example["path"], self.example["source"], [edit]))

    def test_offsets_always_refer_to_the_original_source(self):
        original = self.example["edits"][0]
        second = dict(original, start=17, end=18, replacement="\n")
        previewed = preview(self.example["path"], self.example["source"], [second, original])
        self.assertEqual(previewed, "\n" + self.example["source"][18:])


if __name__ == "__main__":
    unittest.main()
