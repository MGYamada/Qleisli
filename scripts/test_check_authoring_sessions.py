"""Detect accidental evidence loss without turning records into executable input."""
from pathlib import Path
import hashlib
import json
import os
import struct
import sys
import tempfile
import unittest

sys.dont_write_bytecode = True
from check_authoring_sessions import check_session
from native_packet import verification_request


class JudgmentSubject(unittest.TestCase):
    def test_usage_frames_bind_the_caller_and_both_typed_requests(self):
        root = Path(__file__).resolve().parents[1] / "tests/fixtures/authoring_sessions/source-usage-v035"
        self.assertEqual(check_session(root / "session.json"), (5, 5))
        history = json.loads((root / "session.json").read_bytes())
        for n, code in (("01", "type_mismatch"), ("02", "invalid_ir")):
            event = json.loads((root / f"run-{n}.json").read_bytes())
            self.assertEqual(event["stdout"]["diagnostics"][0]["code"], code)
        shared = root.parent / "affine-ownership-v035"
        source = (shared / "attempt-01/main.qli").read_bytes()
        before, after = b"keep(t, u.valid)", b"keep(t, t.valid)"
        self.assertEqual(source.count(before), 1)
        self.assertEqual((shared / "counterexample/main.qli").read_bytes(),
                         source.replace(before, after))
        self.assertEqual(json.loads((root / "run-affine.json").read_bytes())["exit_code"], 0)

        cases = {
            "attempt-03": (root / "attempt-03", "caller", "project", "--qirf-native", None),
            "affine": (shared / "attempt-01", "affine", "affine", "--ordinary-root-check",
                       "finite-ordinary-root-v2"),
            "affine-moved": (shared / "counterexample", "affine-moved", None, "--ordinary-root-check",
                             "finite-ordinary-root-v2"),
            "attempt-05": (root / "attempt-05", "workspace", "workspace", "--qmatch-source-v5-check",
                           "finite-source-basis-context-v5"),
        }
        self.assertEqual(history["frames"].keys(), cases.keys())
        for key, (project, packet, artifact, mode, profile) in cases.items():
            with self.subTest(project=key):
                frame = history["frames"][key]
                self.assertEqual(frame["packet"], f"{packet}.qlv3.hex")
                self.assertEqual(frame.get("artifact"), f"{artifact}.qirf" if artifact else None)
                self.assertEqual(frame["mode"], f"{mode}+R_infty")
                self.assertEqual(frame["scope"], "execution" if profile else "caller")
                wire = bytes.fromhex((root / frame["packet"]).read_text())
                original = verification_request(history["project_version"], frame["mode"], wire)
                self.assertEqual(hashlib.sha256(original).hexdigest(), frame["request_sha256"])
                magic, edition, scope, size, graph, caller, aliases = struct.unpack_from("<4s6I", wire)
                self.assertEqual((magic, edition, scope), (b"QLV3", 2026, 1 if profile else 2))
                self.assertEqual(len(wire), 28 + size + graph + caller + 4 * aliases)
                self.assertEqual(wire[28 + size:32 + size], b"QDV1")
                if artifact:
                    body = (root / frame["artifact"]).read_bytes()
                else:
                    # Only the source copies and their artifact digest differ.
                    # The actual operations, result storage and typed request agree.
                    old = (root / "affine.qirf").read_bytes()
                    body = old.replace(before, after)
                    positive = bytes.fromhex((root / "affine.qlv3.hex").read_text())
                    self.assertEqual(positive.count(before), 2)
                    self.assertEqual(wire, positive.replace(before, after).replace(
                        hashlib.sha256(old).hexdigest().encode(), hashlib.sha256(body).hexdigest().encode()))
                self.assertEqual(wire[28:36], b"QLV1" + struct.pack("<I", len(body)))
                self.assertEqual(wire[40:40 + len(body)], body)
                self.assertEqual(json.loads(body)["sources"], [
                    {"path": "main", "text": (project / "main.qli").read_bytes().decode()}
                ])
                self.assertEqual((project / "Qlirgo.toml").read_bytes(),
                                 (root / "attempt-03/Qlirgo.toml").read_bytes())
                request = wire[40 + len(body):28 + size]
                self.assertEqual(wire[36:40], struct.pack("<I", len(request)))
                if profile:
                    self.assertEqual((caller, aliases), (0, 0))
                    self.assertEqual(json.loads(request)["profile"], profile)
                else:
                    self.assertEqual(request, b"")
                    self.assertEqual(wire[28 + size + graph:32 + size + graph], b"QDV1")
                    self.assertEqual(aliases, 2)
                    self.assertEqual(wire[-8:], struct.pack("<II", 0, 1))

    def test_structural_callers_keep_the_original_programs_and_refusals(self):
        root = Path(__file__).resolve().parents[1] / "tests/fixtures/authoring_sessions/structural-lowering-v034"
        self.assertEqual(check_session(root / "session.json"), (3, 4))
        refused = json.loads((root / "run-02.json").read_bytes())
        self.assertEqual(refused["stdout"]["diagnostics"][0]["code"], "unknown_name")
        for folder, packet, artifact in (("attempt-01", "caller.qlv3.hex", "project.qirf"),
                                         ("attempt-03", "branches.qlv3.hex", "branches.qirf")):
            data = bytes.fromhex((root / packet).read_text())
            body = (root / artifact).read_bytes()
            self.assertEqual(data[:12], b"QLV3" + (2026).to_bytes(4, "little") + (2).to_bytes(4, "little"))
            self.assertEqual(data[28:40], b"QLV1" + len(body).to_bytes(4, "little") + bytes(4))
            self.assertEqual(data[40:40 + len(body)], body)
            self.assertEqual(json.loads(body)["sources"], [
                {"path": name, "text": (root / folder / (name + ".qli")).read_text()} for name in ("leaf", "main")
            ])

    def test_checked_caller_retains_the_exact_project_and_all_attempts(self):
        session = Path(__file__).resolve().parents[1] / "tests/fixtures/authoring_sessions/source-judgments-v033/session.json"
        self.assertEqual(check_session(session), (5, 5))
        history = json.loads(session.read_bytes())
        root = session.parent
        for attempt in history["attempts"]:
            event, = attempt["observations"]
            receipt = json.loads((root / event).read_bytes())
            self.assertEqual(receipt["initial_result"], receipt["stdout"])
        packet = bytes.fromhex((root / history["packet"]).read_text())
        self.assertEqual(hashlib.sha256(packet).hexdigest(),
                         "398e7a75803fa9499d946357b105be1954c44b38da8e8c7ed871318c82fd0351")
        original = (root / history["artifact"]).read_bytes()
        self.assertEqual(packet[:4], b"QLV3")
        self.assertEqual(int.from_bytes(packet[8:12], "little"), 2)
        self.assertEqual(packet[28:32], b"QLV1")
        self.assertEqual(int.from_bytes(packet[32:36], "little"), len(original))
        self.assertEqual(packet[36:40], bytes(4))
        self.assertEqual(packet[40:40 + len(original)], original)
        rows = json.loads(original)["sources"]
        self.assertEqual(rows, [{"path": name, "text": (root / "attempt-05" / (name + ".qli")).read_text()}
                                for name in ("leaf", "main")])


class AuthoringRecords(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        (self.root / "attempt-01").mkdir()
        source = b"observe fn main() -> Bit { 1 }\n"
        (self.root / "attempt-01/main.qli").write_bytes(source)
        (self.root / "context.md").write_text("An informed authoring session.")
        self.event = dict(command=["qleisli", "check", "attempt-01"], recorded_utc="2026-09-28T00:00:00Z", exit_code=0, stdout=dict(format="qleisli.result", version=1, outcome="ok"))
        self.data = dict(format=1, kind="informed_first_attempt", task="example", author="test", project_version="0.1.8", baseline_commit="a" * 40, context="context.md", attempts=[dict(id="attempt-01", reason="initial", sha256={"main.qli": hashlib.sha256(source).hexdigest()}, observations=["check.json"])])
        self.save()

    def save(self):
        (self.root / "session.json").write_text(json.dumps(self.data))
        (self.root / "check.json").write_text(json.dumps(self.event))

    def check(self):
        return check_session(self.root / "session.json")

    def test_first_success_needs_no_fabricated_repair(self):
        self.assertEqual(self.check(), (1, 1))

    def test_snapshot_edits_are_detected(self):
        (self.root / "attempt-01/main.qli").write_text("changed")
        with self.assertRaisesRegex(ValueError, "hash mismatch"):
            self.check()

    def test_project_manifest_hashes_are_checked_for_both_path_forms(self):
        payload = b'schema-version = 2\n[qrate]\nedition = "2026"\n'
        project = self.root / "attempt-01/Qlirgo.toml"
        project.write_bytes(payload)
        for name in ("Qlirgo.toml", "attempt-01/Qlirgo.toml"):
            self.data["attempts"][0]["manifest_sha256"] = {
                name: hashlib.sha256(payload).hexdigest(),
            }
            self.save()
            self.assertEqual(self.check(), (1, 1))
        project.write_bytes(payload + b"\n")
        with self.assertRaisesRegex(ValueError, "manifest hash mismatch"):
            self.check()

    def test_unregistered_source_is_detected(self):
        (self.root / "attempt-01/helper.qli").write_text("extra")
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.check()

    def test_missing_observations_and_false_success_are_detected(self):
        self.event["exit_code"] = 1
        self.save()
        with self.assertRaisesRegex(ValueError, "contradicts"):
            self.check()
        (self.root / "check.json").unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check()

    def test_context_cannot_escape_and_attempts_cannot_disappear(self):
        self.data["context"] = "../outside.md"
        self.save()
        with self.assertRaisesRegex(ValueError, "relative path"):
            self.check()
        self.data["context"] = "context.md"
        self.save()
        (self.root / "attempt-02").mkdir()
        with self.assertRaisesRegex(ValueError, "unregistered attempt"):
            self.check()

    def test_reports_preserve_diagnostics_without_fabricated_command_metadata(self):
        (self.root / "report.json").write_text(json.dumps({"diagnostic": "historical error"}))
        self.data["attempts"][0]["reports"] = ["report.json"]
        self.save()
        self.assertEqual(self.check(), (1, 1))
        (self.root / "report.json").unlink()
        with self.assertRaisesRegex(ValueError, "missing"):
            self.check()

    def test_related_sources_have_independent_hashes_and_local_paths(self):
        source = self.root / "client.qli"
        source.write_bytes(b"client")
        record = dict(id="client-01", reason="related client", sha256={"client.qli": hashlib.sha256(b"client").hexdigest()})
        self.data["source_records"] = [record]
        self.save()
        self.assertEqual(check_session(self.root / "session.json", repository=self.root), (1, 1))
        source.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "source record hash mismatch"):
            check_session(self.root / "session.json", repository=self.root)
        record["sha256"] = {"../client.qli": "0" * 64}
        self.save()
        with self.assertRaisesRegex(ValueError, "relative path"):
            check_session(self.root / "session.json", repository=self.root)


class RetainedSourceRecords(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.repository = Path(temporary.name)
        self.authoring = self.repository / "tests/fixtures/authoring_sessions"
        self.session = self.authoring / "probe/session.json"
        (self.session.parent / "attempt-01").mkdir(parents=True)
        source = b"observe fn main() -> Bit { 1 }\n"
        (self.session.parent / "attempt-01/main.qli").write_bytes(source)
        (self.session.parent / "context.md").write_text("Retained related-source test.")
        event = dict(command=["never-run-recorded-command"], recorded_utc="2026-10-17T00:00:00Z", exit_code=0,
                     stdout=dict(format="qleisli.result", version=1, outcome="ok"))
        (self.session.parent / "check.json").write_text(json.dumps(event))
        self.old = b"use std::quantum::h;\n"
        self.logical = "examples/probe.qli"
        self.digest = hashlib.sha256(self.old).hexdigest()
        self.data = dict(format=1, kind="informed_first_attempt", task="retention", author="test", project_version="0.1.8",
                         baseline_commit="a" * 40, context="context.md", attempts=[dict(id="attempt-01", reason="initial",
                         sha256={"main.qli": hashlib.sha256(source).hexdigest()}, observations=["check.json"])],
                         source_records=[dict(id="related-01", reason="related source", sha256={self.logical: self.digest})])
        self.session.write_text(json.dumps(self.data))
        self.active = self.repository / self.logical
        self.active.parent.mkdir()
        self.active.write_bytes(b"// Current language-owned h needs no import.\n")
        self.copy = self.authoring / "retained-source-records-v1/probe/related-01/examples/probe.qli.txt"
        self.copy.parent.mkdir(parents=True)
        self.copy.write_bytes(self.old)
        self.entry = dict(kind="source_record", session="probe/session.json", id="related-01", path=self.logical,
                          session_sha256=hashlib.sha256(self.session.read_bytes()).hexdigest(), sha256=self.digest,
                          git_commit="b" * 40, git_blob=hashlib.sha1(b"blob " + str(len(self.old)).encode() + b"\0" + self.old).hexdigest())
        self.index = self.authoring / "retained-source-records-v1.json"
        self.write_index()

    def write_index(self):
        self.index.write_text(json.dumps(dict(format=1, entries=[self.entry])))

    def check(self):
        return check_session(self.session, repository=self.repository)

    def test_fixed_copy_preserves_history_without_git_or_current_source_identity(self):
        before = self.session.read_bytes()
        self.assertFalse((self.repository / ".git").exists())
        self.assertEqual(self.check(), (1, 1))
        self.assertEqual(self.session.read_bytes(), before)
        self.assertNotEqual(hashlib.sha256(self.active.read_bytes()).hexdigest(), self.digest)
        self.active.write_bytes(b"another active migration")
        self.assertEqual(self.check(), (1, 1))

    def test_wrong_copy_never_falls_back_to_matching_active_bytes(self):
        self.active.write_bytes(self.old)
        self.copy.write_bytes(b"changed")
        with self.assertRaisesRegex(ValueError, "retained source hash mismatch"):
            self.check()

    def test_missing_copy_does_not_fall_back(self):
        self.active.write_bytes(self.old)
        self.copy.unlink()
        with self.assertRaisesRegex(ValueError, "missing or nonlocal"):
            self.check()

    def test_original_session_and_expected_hash_cannot_drift(self):
        self.session.write_bytes(self.session.read_bytes() + b"\n")
        with self.assertRaisesRegex(ValueError, "original session hash mismatch"):
            self.check()
        self.entry["session_sha256"] = hashlib.sha256(self.session.read_bytes()).hexdigest()
        self.entry["sha256"] = "0" * 64
        self.write_index()
        with self.assertRaisesRegex(ValueError, "original record path/hash"):
            self.check()

    def test_copy_paths_are_derived_and_source_class_is_fixed(self):
        for value in ["../outside.qli", "examples/other.qli", "examples/report.json"]:
            with self.subTest(path=value):
                self.entry["path"] = value
                self.write_index()
                with self.assertRaises(ValueError):
                    self.check()
        self.entry["path"] = self.logical
        self.entry["kind"] = "attempt"
        self.write_index()
        with self.assertRaisesRegex(ValueError, "source_record class"):
            self.check()
        self.entry["kind"] = "source_record"
        self.entry["retained_path"] = "arbitrary/source.qli"
        self.write_index()
        with self.assertRaisesRegex(ValueError, "source_record class"):
            self.check()

    def test_extra_copies_and_unregistered_directory_reject(self):
        (self.copy.parent / "unrelated.qli.txt").write_bytes(b"unrelated")
        with self.assertRaisesRegex(ValueError, "inventory"):
            self.check()
        self.index.unlink()
        with self.assertRaisesRegex(ValueError, "unregistered"):
            self.check()

    def test_recovery_blob_and_duplicate_index_rows_are_checked(self):
        self.entry["git_blob"] = "0" * 40
        self.write_index()
        with self.assertRaisesRegex(ValueError, "recovery blob mismatch"):
            self.check()
        self.entry["git_blob"] = hashlib.sha1(b"blob " + str(len(self.old)).encode() + b"\0" + self.old).hexdigest()
        self.index.write_text(json.dumps(dict(format=1, entries=[self.entry, self.entry])))
        with self.assertRaisesRegex(ValueError, "duplicate retained source"):
            self.check()

    @unittest.skipUnless(hasattr(os, "mkfifo"), "requires POSIX FIFO support")
    def test_unindexed_fifo_is_rejected_without_opening_it(self):
        os.mkfifo(self.copy.parent / "unindexed.fifo")
        with self.assertRaisesRegex(ValueError, "nonregular archive entries"):
            self.check()

    def test_symbolic_link_cannot_replace_retained_copy(self):
        self.copy.unlink()
        self.active.write_bytes(self.old)
        self.copy.symlink_to(self.active)
        with self.assertRaisesRegex(ValueError, "symbolic links"):
            self.check()


if __name__ == "__main__":
    unittest.main()
