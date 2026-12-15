"""Current Raw/basis review record and replay tests. #833.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import contextlib
import io
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import call, patch

import check_successor_continuity as checker
from check_ratification_packet import PacketError


BASE = "a" * 40


class SuccessorEvidence(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.root = Path(directory.name).resolve()
        self.write(checker.REVIEW, (checker.ROOT / checker.REVIEW).read_bytes())
        self.write(checker.SUCCESSOR, b"historical Raw and basis proof\n")
        self.write(checker.DENOTATION_REVIEW, (checker.ROOT / checker.DENOTATION_REVIEW).read_bytes())
        self.write(checker.DENOTATION, (checker.ROOT / checker.DENOTATION).read_bytes())
        self.axioms = (checker.ROOT / checker.continuity.TRANSPORT_STDOUT).read_bytes()
        self.write(checker.continuity.TRANSPORT_STDOUT, self.axioms)
        self.refresh_active_record()

    def write(self, name, content):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(content)

    def refresh_active_record(self):
        files = {name: checker.continuity.digest((self.root / name).read_bytes())
                 for name in (checker.SUCCESSOR, checker.DENOTATION)}
        revision = {"files": files, "sha256": checker.continuity.digest(checker.registry.canonical(files))}
        active = checker.registry.canonical({
            "validation": {"source_revision": revision},
            "continuity": {"format": checker.continuity.LEAN435_FORMAT},
        })
        self.write(checker.initial.CURRENT_PATH, active)
        self.write(checker.constitution.LEDGER_PATH, checker.registry.canonical({
            "current_bindings": [{
                "guarantee_ids": sorted(checker.initial.ENTRIES),
                "evidence": checker.reference(checker.initial.CURRENT_PATH, active),
            }],
        }))

    def test_missing_record_and_required_fields_refuse(self):
        errors = io.StringIO()
        with contextlib.redirect_stderr(errors):
            status = checker.main(["--base-ref", BASE, "--record", str(self.root / "missing.json")])
        self.assertEqual(status, 1)
        self.assertIn("missing.json", errors.getvalue())
        expected = checker.snapshot(self.root, BASE)
        record = dict(expected)
        del record["typed_review"]
        with self.assertRaisesRegex(PacketError, "expected exactly"):
            checker.match_record(record, expected)

    def test_stale_record_and_source_refuse_before_replay(self):
        record = checker.snapshot(self.root, BASE)
        self.write(checker.SUCCESSOR, b"new proof\n")
        with self.assertRaisesRegex(PacketError, "active closure or stale"):
            checker.snapshot(self.root, BASE)
        self.refresh_active_record()
        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution") as verifier:
            with self.assertRaisesRegex(PacketError, "stale or mismatched"):
                checker.qualify(self.root, base_ref=BASE, record=record)
            verifier.assert_not_called()

    def test_rehashed_substitute_cannot_replace_the_fixed_typed_review(self):
        record = checker.snapshot(self.root, BASE)
        weak_review = b"example : True := trivial\n"
        self.write(checker.REVIEW, weak_review)
        record["typed_review"] = checker.reference(checker.REVIEW, weak_review)
        with patch.object(checker, "resolve_base_commit", return_value=BASE):
            with self.assertRaisesRegex(PacketError, "SuccessorReview.lean: SHA-256 mismatch"):
                checker.qualify(self.root, base_ref=BASE, record=record)

    def test_denotation_requires_its_own_review_and_current_source(self):
        record = checker.snapshot(self.root, BASE)
        self.write(checker.DENOTATION, b"example : True := trivial\n")
        with self.assertRaisesRegex(PacketError, "denotation source"):
            checker.snapshot(self.root, BASE)
        self.refresh_active_record()
        with self.assertRaisesRegex(PacketError, "stale or mismatched"):
            checker.match_record(record, checker.snapshot(self.root, BASE))
        self.write(checker.DENOTATION_REVIEW, b"example : True := trivial\n")
        with self.assertRaisesRegex(PacketError, "RecoveredBasisReview.lean: SHA-256 mismatch"):
            checker.snapshot(self.root, BASE)

    def test_refreshed_references_never_waive_the_typed_comparison(self):
        # Lean checks the actual propositions in RecoveredBasisReview.lean.
        # Here the reviewer must propagate its refusal after every current
        # source, ledger and review-record reference has been refreshed.
        original = (self.root / checker.DENOTATION).read_text(encoding="utf-8")
        for name, altered in altered_proofs(original):
            with self.subTest(replacement=name):
                self.write(checker.DENOTATION, altered.encode("utf-8"))
                self.refresh_active_record()
                record = checker.snapshot(self.root, BASE)
                version = f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)"
                with patch.object(checker, "resolve_base_commit", return_value=BASE), \
                     patch.object(checker.constitution, "check_constitution",
                                  return_value={"ledger_sha256": record["ledger"]["sha256"]}) as current, \
                     patch.object(checker.registry, "check",
                                  return_value={"source_revision": record["source_revision_sha256"]}), \
                     patch.object(checker.registry, "run",
                                  side_effect=[version.encode(), self.axioms, PacketError("typed refusal")]) as run:
                    with self.assertRaisesRegex(PacketError, "typed refusal"):
                        checker.qualify(self.root, base_ref=BASE, record=record)
                    self.assertEqual(run.call_args_list[-1], call(checker.DENOTATION_ARGV, self.root / "lean", []))
                    current.assert_called_once_with(self.root, base_ref=BASE)

    def test_record_matching_requires_both_live_proofs(self):
        record = checker.snapshot(self.root, BASE)
        version_line = f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)".encode()
        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution",
                          return_value={"ledger_sha256": record["ledger"]["sha256"]}) as verifier, \
             patch.object(checker.registry, "check",
                          return_value={"source_revision": record["source_revision_sha256"]}) as build, \
             patch.object(checker.registry, "run", side_effect=[version_line, self.axioms, b""]) as run:
            self.assertEqual(checker.qualify(self.root, base_ref=BASE, record=record), record)
            build.assert_called_once_with(self.root)
            self.assertEqual(run.call_args_list, [
                call(["lake", "env", "lean", "--version"], self.root / "lean", []),
                call(checker.REVIEW_ARGV, self.root / "lean", []),
                call(checker.DENOTATION_ARGV, self.root / "lean", []),
            ])
            self.assertEqual(verifier.call_args_list, [
                call(self.root, base_ref=BASE),
                call(self.root, base_ref=BASE, verify_lean=True),
            ])

    def test_altered_live_review_output_refuses(self):
        record = checker.snapshot(self.root, BASE)
        version = f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)".encode()
        for results in ([version, b""], [version, self.axioms, b"warning"]):
            with patch.object(checker, "resolve_base_commit", return_value=BASE), \
                 patch.object(checker.constitution, "check_constitution",
                              return_value={"ledger_sha256": record["ledger"]["sha256"]}), \
                 patch.object(checker.registry, "check",
                              return_value={"source_revision": record["source_revision_sha256"]}), \
                 patch.object(checker.registry, "run", side_effect=results):
                with self.assertRaisesRegex(PacketError, "output differs"):
                    checker.qualify(self.root, base_ref=BASE, record=record)

    def test_inputs_changed_during_typed_replay_refuse(self):
        record = checker.snapshot(self.root, BASE)

        def run(argv, _cwd, _commands):
            if argv == checker.REVIEW_ARGV:
                self.write(checker.SUCCESSOR, b"changed during review\n")
                self.refresh_active_record()
                return self.axioms
            if argv == checker.DENOTATION_ARGV:
                return b""
            return f"Lean (version 4.35.0, test, commit {checker.continuity.LEAN435_COMMIT}, Release)".encode()

        with patch.object(checker, "resolve_base_commit", return_value=BASE), \
             patch.object(checker.constitution, "check_constitution",
                          return_value={"ledger_sha256": record["ledger"]["sha256"]}), \
             patch.object(checker.registry, "check",
                          return_value={"source_revision": record["source_revision_sha256"]}), \
             patch.object(checker.registry, "run", side_effect=run):
            with self.assertRaisesRegex(PacketError, "inputs changed during replay"):
                checker.qualify(self.root, base_ref=BASE, record=record)

    def test_missing_scoped_ledger_binding_refuses(self):
        self.write(checker.constitution.LEDGER_PATH, b'{"current_bindings":[]}')
        with self.assertRaisesRegex(PacketError, "does not bind both"):
            checker.snapshot(self.root, BASE)


def altered_proofs(source):
    mutations = {
        "unrelated singleton": (
            ("binding.artifact.programs[binding.artifact.root]?", "#[checked.root.program][0]?"),
            ("meaning.root.original,", "rfl,"),
        ),
        "equal width only": (
            ("embed input = request.signature", "width (embed input) = width request.signature"),
            ("interfaceMatch,exactInput,present", "interfaceMatch,congrArg width exactInput,present"),
        ),
        "ownership alone": (
            ("Semantics.ClassicalScope.ScopeSafe checked.root.program", "True"),
            ("meaning.root.scopes,", "True.intro,"),
        ),
    }
    for name, edits in mutations.items():
        candidate = source
        for before, after in edits:
            if candidate.count(before) != 1:
                raise ValueError(f"missing or repeated mutation point for {name}")
            candidate = candidate.replace(before, after)
        yield name, candidate


def altered_raw_proofs(source):
    """Weaken just the caller theorem while preserving every earlier proof."""
    prefix, marker, request = source.partition("theorem accepted_original_request ")
    if not marker:
        raise ValueError("missing accepted request")
    cases = {
        "unrelated historical root": (
            ("historical.val.programs[historical.val.root]? = some program", "#[program][0]? = some program"),
            ("program,original,current,ownership", "program,_original,current,ownership"),
            ("equation,original,Option.some.inj", "equation,rfl,Option.some.inj"),
        ),
        "missing output basis": (
            ("historical.val.rootInterface = some (basis.val,basis.val)",
             "historical.val.rootInterface.map Prod.fst = some basis.val"),
            ("exact congrArg some (Prod.ext (HistoricalBasis.embed_injective interface.1)\n"
             "        (HistoricalBasis.embed_injective interface.2))",
             "exact congrArg some (HistoricalBasis.embed_injective interface.1)"),
        ),
    }
    for name, edits in cases.items():
        candidate = request
        for before, after in edits:
            if candidate.count(before) != 1:
                raise ValueError(f"missing or repeated mutation point for {name}")
            candidate = candidate.replace(before, after)
        yield name, prefix + marker + candidate


def verify_lean_refusals():
    """Each substitution must prove its own claim, then fail the fixed type."""
    check_mutations(checker.DENOTATION, checker.DENOTATION_REVIEW, checker.DENOTATION_REVIEW_SHA256,
                    "Qleisli.HistoricalDenotation", altered_proofs,
                    "acceptedDenotation bytes hasRequest work left ok")
    check_mutations(checker.SUCCESSOR, checker.REVIEW, checker.REVIEW_SHA256,
                    "Qleisli.HistoricalRawBasisReview", altered_raw_proofs,
                    "accepted_original_request binding request supplied historical basis")


def check_mutations(proof, fixture, digest, module, variants, expected_application):
    source = (checker.ROOT / proof).read_text(encoding="utf-8")
    review = checker.checked_file(checker.ROOT, fixture, digest).decode("utf-8")
    header = f"import {module}\n"
    if not review.startswith(header):
        raise ValueError(f"unexpected review import for {module}")
    # Use source in place of the import, with no changes to the fixed examples.
    examples = review[len(header):]
    with tempfile.TemporaryDirectory() as directory:
        probe = Path(directory) / "Qualification.lean"

        def compile_source(text, *, refusal=False):
            probe.write_text(text, encoding="utf-8")
            command = [*checker.DENOTATION_ARGV[:-1], str(probe)]
            outcome = subprocess.run(command, cwd=checker.ROOT / "lean",
                                     capture_output=True, text=True, timeout=180)
            if refusal:
                if (outcome.returncode == 1 and not outcome.stderr
                        and "error: Type mismatch" in outcome.stdout
                        and expected_application in outcome.stdout):
                    return
            elif outcome.returncode == 0 and not outcome.stderr:
                return
            raise ValueError(f"unexpected Lean result {outcome.returncode}: "
                             f"{outcome.stdout[:1400]} {outcome.stderr[:400]}")

        compile_source(source + examples)
        for name, candidate in variants(source):
            compile_source(candidate)
            compile_source(candidate + examples, refusal=True)
            print(f"{name} accepted alone and rejected by the fixed specialization", flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--verify-lean"]:
        verify_lean_refusals()
    else:
        unittest.main()
