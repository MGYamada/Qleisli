"""Bind the v0.3.2 native reference to a separately replayed example and proof record.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from html import unescape
from html.parser import HTMLParser
import json
from pathlib import Path
import re

from check_distribution import clean_candidate, tracked_files
from check_maintained_support import _verify_support, selected_pin, verify_native_runtime, verify_stdlib_support
from check_qlirgo_support import TOOLS
from check_qleisli_sources import file_digest, inventory
from check_ratification_packet import json_object
from check_release_ready import COMMIT, SHA, digest, git, require
from stdlib_site import EVIDENCE, NATIVE_ROOT

# These pins select only the #882 documentation rehearsal. Keep the ordinary
# source audit and every registry or installed pairing independent.
CANDIDATE = "c194dfdaf36dbdab44288ec7dcc4bb57a3679150"
COMPANION = "b92503037a0d1475fd1321c9391cf45ab11e304c"
STAGED = "0dbea4fec80176e26f1bc637d89fbdbede26dfc4"
PLAN = "qrates/qlidoc/src/evidence/stdlib-plan.json"
RECORD = "qrates/qlidoc/src/evidence/stdlib-record.json"
# SHA-256 of the sorted path-to-SHA-256 map after staging, excluding only the
# measured record. The map includes the plan, Lean driver and non-Cargo files.
SOURCE_SHA256 = "525c042a0cd6d0a9941f1e8ed82ec4d2dfd605f8b8dec27d4682a8be31f8c7a6"


class EvidenceFacts(HTMLParser):
    """Read the plain dt/dd fields emitted by the 0.3.2 qlidoc renderer."""

    def __init__(self):
        super().__init__()
        self.fields = {None: {}}
        self.section = self.tag = self.label = None

    def handle_starttag(self, tag, attrs):
        require(self.tag is None, "unexpected markup in a qlidoc fact")
        if tag == "section":
            name = dict(attrs).get("id")
            require(self.section is None and name and name not in self.fields and self.label is None,
                    "missing or duplicate qlidoc record")
            self.fields[name] = {}
            self.section = name
        if tag in ("dt", "dd"):
            require((tag == "dt") == (self.label is None), "missing qlidoc fact label or value")
            self.tag, self.text = tag, ""

    def handle_data(self, data):
        if self.tag is not None:
            self.text += data

    def handle_endtag(self, tag):
        if tag == "section":
            require(self.section and self.tag is None and self.label is None, "incomplete qlidoc record")
            self.section = None
        if tag in ("dt", "dd"):
            require(self.tag == tag and self.text, "incomplete qlidoc fact")
            if tag == "dt":
                self.label = self.text
            else:
                fields = self.fields[self.section]
                require(self.label not in fields, "duplicate qlidoc fact")
                fields[self.label] = self.text
                self.label = None
            self.tag = None

    def verify(self, commit):
        self.close()
        require(self.tag is None and self.label is None and self.section is None, "unclosed qlidoc record")
        examples = ("identity-measurement", "bell-pair")
        require(self.fields.keys() == {None, *examples, "lean-proof"}, "unexpected qlidoc record set")
        proof = self.fields["lean-proof"]
        require(self.fields[None].get("Qleisli source commit") == proof.get("Proof source commit") == commit,
                "qlidoc evidence identifies a different source")
        require(proof.get("Lean replay") == "Verified" and all(
            self.fields[name].get("Ordinary check") == "Passed" and self.fields[name].get("Execution") == "Matched"
            for name in examples), "failed or stale qlidoc evidence")


def check_pages_evidence(site, report, scope):
    # The release-site manifest comes from the asset. Its producer and native
    # file inventory must also match the independently reviewed requirements.
    selection = scope.get("pages_evidence")
    native = {path.removeprefix(NATIVE_ROOT + "/"): value for path, value in report["files"].items()
              if path.startswith(NATIVE_ROOT + "/")}
    require(type(selection) is dict and selection.get("reference_sha256") == report["inputs"]["stdlib-html"]
            and selection.get("native") == native and EVIDENCE in native,
            "Pages requires the independently reviewed stdlib reference and native files")
    content = (site / NATIVE_ROOT / EVIDENCE).read_bytes()
    require(digest(content) == native[EVIDENCE], "qlidoc evidence changed during verification")
    parser = EvidenceFacts()
    parser.feed(content.decode("utf-8"))
    parser.verify(report["candidate"]["commit"])


def source_record(db, child):
    require(COMMIT.fullmatch(child) and git(db, "--no-replace-objects", "rev-parse", child + "^").decode().strip() == STAGED
            and git(db, "--no-replace-objects", "rev-parse", STAGED + "^").decode().strip() == COMPANION,
            "unexpected staged companion or evidence parent")
    changed = git(db, "--no-replace-objects", "diff", "--no-renames", "--name-only", STAGED, child)
    require(changed.decode().splitlines() == [PLAN, RECORD], "expected only the replayed plan and record")
    sources = tracked_files(db, child)
    hashes = {name: digest(entry.data) for name, entry in sources.items() if name != RECORD}
    require(all(f.mode == 0o644 for f in sources.values())
            and digest(json.dumps(hashes, sort_keys=True).encode()) == SOURCE_SHA256,
            "the staged build differs from the reviewed source inventory")
    hashes[RECORD] = digest(sources[RECORD].data)
    tree = git(db, "--no-replace-objects", "rev-parse", child + "^{tree}").decode().strip()
    return dict(source=COMPANION, parent=STAGED, child=child, tree=tree, files=hashes,
                record=json_object(sources[RECORD].data, "replayed stdlib evidence"))


def verify_record(reference, replay, content):
    record = replay["record"]
    proof = record["proof"]
    files = replay["files"].copy()
    raw = (json.dumps(record, indent=2, sort_keys=True, allow_nan=False, ensure_ascii=False) + "\n").encode()
    require(files.pop(RECORD) == digest(raw)
            and digest(json.dumps(files, sort_keys=True).encode()) == SOURCE_SHA256
            and record["plan_sha256"] == "sha256:" + files[PLAN]
            and proof["driver_sha256"] == "sha256:" + files["qrates/qlidoc/src/evidence/Docproof.lean"],
            "the replay source, plan, proof driver or measured record changed")
    require(record["format"] == "qlidoc.stdlib-evidence" and type(record["version"]) is int and record["version"] == 1
            and record["qleisli_commit"] == proof["qleisli_commit"] == CANDIDATE
            and record["std_source_id"] == reference["source_id"]
            and record["std_manifest_sha256"] == reference["effective_std"]["manifest_sha256"]
            and SHA.fullmatch(replay["compiler_sha256"])
            and record["tools"] == {"checker": "sha256:" + reference["kernel_sha256"],
                                    "qleisli": "sha256:" + replay["compiler_sha256"],
                                    "qlirgo": "sha256:" + reference["tools"]["qlirgo"]},
            "the stdlib replay does not identify the selected source and tools")
    text = content.decode("utf-8")
    parser = EvidenceFacts()
    parser.feed(text)
    parser.verify(CANDIDATE)
    fields = parser.fields
    require(fields[None] == {"Qleisli source commit": CANDIDATE, "Stdlib source ID": record["std_source_id"],
                             "Stdlib manifest digest": record["std_manifest_sha256"],
                             "Ordinary check executable": record["tools"]["qlirgo"],
                             "Qleisli runner": record["tools"]["qleisli"], "Native checker": record["tools"]["checker"]},
            "rendered source or tool identities differ from the replay")
    expected = {"identity-measurement": {"0": 1}, "bell-pair": {"00": 0.5, "11": 0.5}}
    require(record["examples"].keys() == expected.keys(), "wrong stdlib example set")
    for name, targets in expected.items():
        item, rendered = record["examples"][name], fields[name]
        values = item["observed"]
        require(item["check"] == item["execution"] == "passed" and values.keys() == targets.keys()
                and all(type(values[k]) in (float, int) and abs(values[k] - v) <= 1e-9 for k, v in targets.items())
                and rendered["Observed"] == ", ".join(f"{k}: {v}" for k, v in sorted(values.items()))
                and rendered["Expected"] == ("0 with probability 1" if name == "identity-measurement"
                                              else "00: 0.5, 11: 0.5")
                and rendered["Distribution tolerance"] == "0.000000001"
                and rendered["Example source ID"] == item["source_id"]
                and rendered["Example manifest"] == item["manifest_sha256"],
                f"{name} disagrees with the verified example")
    lean = fields["lean-proof"]
    labels = {"Theorem": "theorem", "Lean commit": "lean_commit", "mathlib revision": "mathlib_revision",
              "Lake manifest": "lake_manifest_sha256", "Replayed module": "compiled_module_sha256",
              "Lean executable": "lean_sha256", "Lake executable": "lake_sha256",
              "Lean replay executable": "leanchecker_sha256", "Theorem inspection source": "driver_sha256"}
    require(proof["status"] == "verified" and proof["replay"] == "module_with_pinned_imports"
            and proof["theorem"] == "Qleisli.QftGraph.check_fourier" and lean["Module"] == "Qleisli.QftGraph"
            and lean["Lean toolchain"] == "leanprover/lean4:v4.35.0"
            and lean["Replay scope"] == "The theorem module with pinned imports"
            and lean["Axioms"] == ", ".join(sorted(proof["axioms"]))
            and all(lean[label] == proof[key] for label, key in labels.items()),
            "rendered Lean evidence disagrees with the replay")
    section = text.split('id="lean-proof"', 1)[-1].split("</section>", 1)[0]
    statements = re.findall(r'<h3>Proposition</h3><pre tabindex="0"><code>(.*?)</code></pre>', section, re.S)
    lists = re.findall(r'<h3>Parameters and premises</h3><ul>(.*?)</ul>', section, re.S)
    require(len(statements) == len(lists) == 1 and unescape(statements[0]) == proof["proposition"]
            and len(proof["parameters"]) == 9
            and unescape(lists[0]) == "".join(f"<li><code>{p}</code></li>" for p in proof["parameters"]),
            "the rendered theorem or its premises differ from the replay")


def compare_audits(original, current, before, after):
    for key in ("candidate", "context", "product_version", "toolchains", "kernel_sha256",
                "native_runtime_report_sha256", "support_package_sha256", "audit"):
        require(before[key] == after[key], f"the two maintained source checks disagree on {key}")
    for name, old in before["workspaces"].items():
        new = after["workspaces"][name]
        for key in ("original_manifest_sha256", "linked_manifest_sha256", "original_lock_sha256", "linked_lock_sha256"):
            require(old[key] == new[key], f"the Pages build changed {name} {key}")
    for key in ("source_id", "effective_std", "public_declarations", "signature_probes", "qlidoc_index_sha256"):
        require(original[key] == current[key], f"the reference changed {key}")
    for key, allowed in (("tools", "qlidoc"), ("html", EVIDENCE)):
        a, b = original[key], current[key]
        require(a.keys() == b.keys() and {k for k in a if a[k] != b[k]} == {allowed},
                f"only {allowed} may change in the replayed {key}")


def verify_pair(root, reference, identity, context, audit_path, package_path, work, evidence):
    """Keep the ordinary pin mandatory. Admit a replay only beside that audit."""
    require(context is None and identity["product_version"] == "0.3.2" and identity["commit"] == CANDIDATE,
            "Pages replay is restricted to the reviewed v0.3.2 candidate")
    replay = reference["pages_replay"]
    original_dir = work / "ordinary"
    original_path, original_audit = original_dir / "stdlib/reference.json", original_dir / "report.json"
    require(replay["verifier"] == clean_candidate(Path(__file__).resolve().parents[1])["commit"],
            "assemble with the same clean verifier used to generate Pages")
    derived = source_record(work / "objects.git", replay["child"])
    require(all(replay[key] == value for key, value in derived.items()),
            "the record differs from the staged companion source")
    kernel = (root / "lean-kernel/.lake/build/bin/qleisli-kernel").resolve(strict=True)
    native = verify_native_runtime(root, kernel, file_digest(kernel), work / "native-runtime/results.json")
    require(native == reference["native_runtime_report_sha256"] and file_digest(kernel) == reference["kernel_sha256"]
            and file_digest(work / "compiler/release/qleisli") == replay["compiler_sha256"]
            and set(reference["tools"]) == set(TOOLS)
            and all(file_digest(work / "build/target/release" / name) == reference["tools"][name] for name in TOOLS),
            "replay used different compiler, checker or companion binaries")
    raw = original_path.read_bytes()
    require(digest(raw) == replay["original_reference_sha256"], "changed original reference")
    original = json_object(raw, "original reference")
    require(original["format"] == "qleisli.stdlib-api-reference" and original["version"] == 2
            and original["status"] == "passed" and original["qualification"] == "non-registry"
            and original["context"] == context and original["product_version"] == identity["product_version"]
            and "pages_replay" not in original and original["html"] == inventory(original_dir / "stdlib/html")
            and set(original["tools"]) == set(TOOLS)
            and all(file_digest(original_dir / "target/release" / name) == original["tools"][name] for name in TOOLS),
            "invalid original v0.3.2 reference")
    original_sha, package_sha = verify_stdlib_support(root, original, identity, context, original_audit, package_path)
    pin = selected_pin(root, "0.3.2") | {"commit": replay["child"]}
    current_sha, current_package = _verify_support(root, reference, identity, context, audit_path, package_path, pin)
    before, after = original_audit.read_bytes(), audit_path.read_bytes()
    require(package_sha == current_package and digest(before) == original_sha and digest(after) == current_sha
            and digest(evidence) == reference["html"][EVIDENCE], "replay inputs changed during verification")
    compare_audits(original, reference, json_object(before, "original audit"), json_object(after, "Pages audit"))
    verify_record(reference, replay, evidence)
    return current_sha, package_sha, digest(raw), original_sha
