"""Compare independently invoked QLT, QCP and QDB reports on shared inputs."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.

import argparse
from copy import deepcopy
from hashlib import sha256
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

REPOSITORY = Path(__file__).resolve().parents[2]
HERE = REPOSITORY / "tests/fixtures"
CASES = REPOSITORY / "tests/fixtures/authoring_sessions/analysis-v036"
ROOT = CASES / "first-source"
LINE = "--target=clifford-t-line"


def digest(value):
    encoded = json.dumps(value, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + "\n"
    return sha256(encoded.encode()).hexdigest()


class Analysis(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.directory = Path(temp.name)
        self.root = self.directory / "copy"
        shutil.copytree(ROOT, self.root)

    def cli(self, *args, status=0):
        output = subprocess.run([options.exe, *args, "--format=json"],
                                capture_output=True, timeout=240)
        self.assertEqual(output.returncode, status, (args, output.stdout[:800], output.stderr[:500]))
        self.assertEqual(output.stderr, b"")
        return json.loads(output.stdout)

    def profile(self, entry, *flags, root=ROOT, status=0):
        return self.cli("profile", root, "--entry=main::"+entry, *flags, status=status)["result"]

    def test_shared_checked_measurements_and_budget_regression(self):
        record = REPOSITORY / "tests/fixtures/authoring_sessions/analysis-v036/baseline.json"
        baseline = json.loads(record.read_text())
        self.assertEqual([row["exit"] for row in baseline["records"]], [0, 1, 2, 2, 0, 0, 1])
        for file, expected in baseline["sources"].items():
            self.assertEqual(sha256((CASES / file).read_bytes()).hexdigest(), expected)
        qlt = self.cli("test", ROOT)
        self.assertEqual(qlt, self.cli("test", self.root))
        cases = qlt["result"]["cases"]
        self.assertEqual(len({c["case_id"] for c in cases}), 8)
        self.assertEqual(qlt["result"]["passed"], 8)
        for i, case in enumerate(cases):
            flags = []
            if i < 4:
                self.assertEqual(case["parameter"], dict(name="n", value=i))
                flags = [f"--nat=n={i}"]
            if i == 7:
                flags = [LINE]
            m = self.profile(case["entry"].split("::")[-1], *flags)
            cost = case["cost"]
            self.assertEqual((case["subject"], cost["profile"]), (m["subject"], m["profile"]))
            if i == 7:
                m = m["target"]
                for field in ("artifact_sha256", "binding_sha256"):
                    self.assertEqual(m[field], cost[field])
            self.assertEqual(cost["actual"], m[cost["metric"]])
        tests = self.root / "tests/cost.qlt"
        tests.write_text(tests.read_text().replace("<= 7", "<= 3"))
        bad = self.cli("test", self.root, status=1)["result"]
        self.assertEqual(bad["passed"], 7)
        final = bad["cases"][-1]
        self.assertEqual(final["outcome"], "mismatch")
        self.assertEqual(final["difference"]["actual"], 4)
        self.assertEqual(final["difference"]["expected"], 3)
        self.assertEqual(final["cost"]["binding_sha256"], cases[-1]["cost"]["binding_sha256"])

    def test_line_layout_and_schedule_replay(self):
        direct = self.profile("distant", "--target=clifford-t")
        line = self.profile("distant", LINE)
        self.assertEqual(line, self.profile("distant", LINE))
        self.assertEqual(line["subject"], direct["subject"])
        self.assertNotEqual(line["target"]["binding_sha256"], direct["target"]["binding_sha256"])
        self.assertEqual(direct["target"]["depth"], 3)
        t = line["target"]
        self.assertEqual([t[k] for k in ("gate_count", "two_qubit_gates", "routing_cnots",
                                         "routing_swaps", "depth")], [7, 4, 3, 1, 6])
        self.assertEqual([t[k] for k in ("logical_qubits", "synthesis_qubits", "routing_qubits",
                                         "ancillas", "peak_live")], [3, 0, 0, 0, 3])
        self.assertEqual(line["target_t_count"], 1)
        artifact = t["artifact"]
        self.assertEqual(digest(artifact), t["artifact_sha256"])
        self.assertEqual(digest(dict(subject=line["subject"], target_sha256=digest(artifact))),
                         t["binding_sha256"])
        self.assertEqual(artifact["edges"], [[0, 1], [1, 2]])
        self.assertEqual(artifact["output_order"], [1, 0, 2])
        self.assertEqual(artifact["final_layout"], [1, 0, 2])
        self.assertEqual([(g["op"], g["wires"], g["routing"]) for g in artifact["gates"]],
                         [("H", [0], False), ("CNOT", [0, 1], True), ("CNOT", [1, 0], True),
                          ("CNOT", [0, 1], True), ("CNOT", [1, 2], False),
                          ("H", [0], False), ("T", [2], False)])
        free = [0, 0, 0]
        for gate in artifact["gates"]:
            layer = 1 + max(free[w] for w in gate["wires"])
            self.assertEqual(gate["layer"], layer)
            for wire in gate["wires"]:
                free[wire] = layer
        self.assertEqual(max(free), t["depth"])

        # Reverse direction, subsequent gates on displaced wires, and a final
        # logical permutation. Replay the physical CNOTs on every basis input.
        (self.root / "main.qli").write_text("""use std::gate::cnot;
pub unitary fn route(a: Q<Bit>, b: Q<Bit>, c: Q<Bit>, d: Q<Bit>)
        -> (Q<Bit>, Q<Bit>, Q<Bit>, Q<Bit>) {
    let (d, a) = cnot(d, a);
    let (a, c) = cnot(a, c);
    let (b, d) = cnot(b, d);
    (c, d, b, a)
}
""")
        t = self.profile("route", LINE, root=self.root)["target"]
        artifact = t["artifact"]
        self.assertGreaterEqual(t["routing_swaps"], 2)
        for n in range(16):
            sites = [(n >> i) & 1 for i in range(4)]
            a, b, c, d = sites
            for gate in artifact["gates"]:
                self.assertEqual(gate["op"], "CNOT")
                control, target = gate["wires"]
                self.assertEqual(abs(control-target), 1)
                sites[target] ^= sites[control]
            a ^= d
            c ^= a
            d ^= b
            self.assertEqual([sites[i] for i in artifact["output_order"]], [c, d, b, a])

    def test_exact_reference_and_document_examples(self):
        design = HERE / "qlt_design/first-source"
        original = (design / "subjects.qli").read_text()
        block = original[original.index("/// Future QLT"):]
        (self.root / "subjects.qli").write_text(block)
        shutil.copyfile(design / "tests/reference.qlt", self.root / "tests/cost.qlt")
        examples = self.cli("test", self.root)["result"]["cases"]
        self.assertEqual([x["parameter"]["value"] for x in examples], [1, 2, 3])
        self.assertTrue(all(x["subject"] is None and x["assurance"] == "reference_only"
                            for x in examples))
        self.assertGreater(sum(x["work_used"] for x in examples), 0)
        docs = self.cli("test", self.root, "--doc")["result"]["cases"]
        self.assertEqual([x["file"] for x in docs], ["main.qli", "subjects.qli"])
        self.assertEqual((docs[0]["line"], docs[0]["column"], docs[0]["doc_fence_line"]), (12, 9, 6))
        self.assertEqual(docs[1]["test"], "identity_example")

        # A separate qrate with CRLF, inner and outer documentation, no tests
        # root, and inert examples in a nested comment and a different fence.
        project = self.directory / "doc"
        (project / "src").mkdir(parents=True)
        (project / "Qlirgo.toml").write_text(
            'schema-version=2\n[qrate]\nedition="2026"\n[source]\nroot="src"\n')
        example = """/// ```qlt
/// use qli::main::echo;
/// use qlt::math::identity;
/// #[test] fn again(){
///     assert_eq!(denote(echo), identity(2));
/// }
/// ```
"""
        inert = """/*
/// ```qlt
/// not an assertion
/// ```
*/
/// ````text
/// ```qlt
/// not an assertion
/// ```
/// ````
"""
        text = example.replace("///", "//!") + inert + example + "pub unitary fn echo(q:Q<Bit>)->Q<Bit>{q}\n"
        module = project / "src/main.qli"
        module.write_bytes(text.replace("\n", "\r\n").encode())
        result = self.cli("test", project, "--qrate", "--doc")["result"]
        self.assertEqual(result["passed"], 2)
        first, second = result["cases"]
        self.assertNotEqual(first["case_id"], second["case_id"])
        self.assertEqual([(c["file"], c["line"], c["column"]) for c in result["cases"]],
                         [("src/main.qli", 5, 9), ("src/main.qli", 22, 9)])
        module.write_text(text.replace("identity(2)", "identity(1)", 1))
        bad = self.cli("test", project, "--qrate", "--doc", status=1)["result"]
        self.assertEqual(bad["cases"][0]["line"], 5)
        self.assertEqual(bad["cases"][0]["outcome"], "invalid_reference")
        module.write_text(text.replace("assert_eq!", "invalid!", 1))
        self.assertIn("src/main.qli:5:9:", self.cli("test", project, "--qrate", "--doc",
                                                   status=1)["result"]["message"])
        module.write_text(text.replace("/// ```\npub", "/// still open\npub"))
        self.assertIn("unclosed qlt fence", self.cli("test", project, "--qrate", "--doc",
                                                    status=1)["result"]["message"])

    def test_parameter_bounds_and_unavailable_costs(self):
        tests = self.root / "tests/cost.qlt"

        def source(bounds, body, arg="n"):
            return f"""use qli::main::echo;
#[test(n in {bounds})] fn sample({arg}: usize) {{ {body} }}
"""
        assertion = "assert!(cost(echo).primitive_operations <= 2);"
        for bounds, body, arg, reason in [
                ("0..0", assertion, "n", "empty parameter"),
                ("2..=1", assertion, "n", "empty parameter"),
                ("0..=4294967295", assertion, "n", "256 cases"),
                ("1..=2", assertion, "m", "expected 'n'"),
                ("0..129", assertion * 2, "n", "256 assertions"),
                ("0..64", " " * 17000 + assertion, "n", "expanded test bodies"),
                ("64..65", "assert_eq!(cost(echo).controls, 1 << n);", "n", "shift out of range")]:
            tests.write_text(source(bounds, body, arg))
            self.assertIn(reason, self.cli("test", self.root, status=1)["result"]["message"])
        tests.write_text(source("4294967294..=4294967295", assertion))
        same = self.cli("test", self.root)["result"]["cases"]
        self.assertEqual(same[0]["subject"], same[1]["subject"])
        self.assertNotEqual(same[0]["case_id"], same[1]["case_id"])
        tests.write_text(source("0..2", "assert_eq!(cost(echo).target_t_count, 0);"))
        unavailable = self.cli("test", self.root, status=1)["result"]["cases"]
        self.assertEqual([t["outcome"] for t in unavailable], ["unsupported", "unsupported"])
        tests.write_text(source("0..1", "assert_eq!(cost(echo, lifetimes).peak_live, 1);"))
        c = self.cli("test", self.root)["result"]["cases"][0]
        qcp = self.profile("echo", "--lifetimes")
        self.assertEqual(c["cost"]["actual"], qcp["peak_live"])
        self.assertEqual(c["subject"], qcp["subject"])
        tests.write_text(source("0..65", "assert_eq!(cost(echo, clifford_t_line).depth, 2);"))
        limited = self.cli("test", self.root, status=1)["result"]
        self.assertEqual(limited["cost_work_reserved"], limited["cost_work_limit"])
        self.assertEqual(limited["passed"], 64)
        self.assertEqual(limited["cases"][-1]["outcome"], "work_limit")


    def test_plain_numerical_replay_stays_compatible_and_doc_replay_binds_coordinates(self):
        source = "use std::state::init0;\npub observe fn coin() -> Bit { measure_z(h(init0())) }\n"
        check = ("use qli::main::coin;\nuse qlt::sim::distribution;\n"
                 "#[test] fn a(){assert_close!(probabilities(coin),distribution([1,0],1));}\n")
        module = self.root / "main.qli"
        module.write_text(source)
        (self.root / "tests/cost.qlt").write_text(check)
        prior = self.directory / "qlt.json"
        for args in ([], ["--doc"]):
            if args:
                module.write_text("/// ```qlt\n" + "".join("/// "+s+"\n" for s in check.splitlines())
                                  + "/// ```\n" + source)
            old = self.cli("test", self.root, *args, status=1)
            row = old["result"]["cases"][0]
            if not args:
                self.assertFalse({"column","doc_fence_line","cost","parameter"} & row.keys())
            prior.write_text(json.dumps(old))
            debug = ["debug", self.root, f"--qlt-report={prior}", "--case="+row["case_id"], *args]
            result = self.cli(*debug)
            self.assertEqual(result["result"]["status"], "reproduced_numerical_mismatch")
            if args:
                row["column"] += 1
                prior.write_text(json.dumps(old))
                self.assertEqual(self.cli(*debug, status=1)["result"]["code"], "stale_subject")

    def test_exact_totals_include_exhausted_comparisons(self):
        # Each call is under its individual ceiling. Together the identical
        # bodies run out of exact comparison work in the second file.
        action = "h(" * 32 + "a" + ")" * 32
        (self.root / "main.qli").write_text(
            "pub unitary fn prob(q:Q<(Bit,Bits<5>)>) -> Q<(Bit,Bits<5>)> {"
            "let (a,b)=split(q); join(" + action + ",b) }")
        for name in ("cost", "more"):
            (self.root / f"tests/{name}.qlt").write_text(
                "use qli::main::prob; use qlt::math::identity; #[test(n in 0..7)] "
                "fn budget(n: usize) { assert_eq!(denote(prob), identity(64)); }")
        result = self.cli("test", self.root, status=1)["result"]
        rows = result["cases"]
        self.assertEqual([c["outcome"] for c in rows], ["passed"]*12 + ["work_limit"]*2)
        self.assertEqual(sum(c["work_used"] for c in rows), result["exact_work_used"])
        self.assertGreater(rows[12]["work_used"], 0)
        self.assertLessEqual(result["exact_work_used"], result["exact_work_limit"])

    def test_recorded_lean_evidence_binds_the_original_obligations(self):
        # Check historical records as data. Only the explicit --qptl run below
        # requests a new proof, after checking the current environment.
        for entry in ("negate", "echo", "crossed", "ordered"):
            path = REPOSITORY / f"tests/fixtures/authoring_sessions/analysis-v036/lean/{entry}.json"
            record = json.loads(path.read_bytes())["result"]
            goal = record["obligation"]
            self.assertEqual(goal["subject"]["entry"], "main::" + entry)
            self.assertEqual(digest(goal), record["obligation_sha256"])
            proof = record["proof"]
            self.assertEqual(digest(goal), proof["obligation_sha256"])
            self.assertEqual(proof["status"], "kernel_checked")
            self.assertEqual(proof["axioms"], ["Classical.choice", "Quot.sound", "propext"])
            self.assertEqual(proof["conclusion"], "entry_inequality" if entry in ("negate", "crossed")
                             else "operator_equality")
            self.assertEqual(len(proof["lean_sha256"]), 64)

    def test_ordered_equations_and_replay(self):
        for name, location, witness in [
            ("negate", 18, dict(kind="phase", row=0, column=0, implementation_row=0,
                                actual="-1", expected="1")),
            ("echo", 15, None),
            ("crossed", 20, dict(kind="axis_order", row=1, column=1, implementation_row=2,
                                  actual="0", expected="1")),
            ("ordered", 21, None),
        ]:
            flags = ["--exact", "--claim=I", f"--entry=main::{name}"]
            if options.qptl:
                flags.append(f"--qptl={options.qptl}")
            original = self.cli("debug", ROOT, *flags)
            data = original["result"]
            self.assertEqual(data["comparison"]["witness"], witness)
            self.assertEqual(data["status"], "counterexample" if witness else
                             "proved" if options.qptl else "equal")
            goal = data["obligation"]
            self.assertEqual(data["obligation_sha256"], digest(goal))
            entry = goal["source_map"]["entry"]
            self.assertEqual((entry["file"], entry["line"], entry["column"]), ("main.qli", location, 16))
            module = (ROOT / entry["file"]).read_bytes()
            self.assertEqual(module[entry["start_byte"]:entry["end_byte"]], name.encode())
            self.assertEqual(goal["ir"]["pointer"], f'/definitions/{goal["ir"]["implementation"]}/body')
            if options.qptl:
                self.assertEqual(data["assurance"], "kernel_checked")
                self.assertEqual(data["proof"]["conclusion"],
                                 "entry_inequality" if witness else "operator_equality")
                self.assertTrue(set(data["proof"]["axioms"]) <= {"propext", "Classical.choice", "Quot.sound"})
            else:
                self.assertIsNone(data["proof"])
                self.assertEqual(data["assurance"], "exact_comparison")
            prior = self.directory / f"{name}.json"
            prior.write_text(json.dumps(original))
            replay = self.cli("debug", self.root, *flags, f"--replay={prior}")
            self.assertEqual(original, replay)

    def test_replay_rejects_changed_names_contracts_dependencies_and_evidence(self):
        flags = ["--exact", "--claim=I", "--entry=main::negate"]
        original = self.cli("debug", self.root, *flags)
        prior = self.directory / "report.json"
        for path, value in [
            ("obligation.source_map.entry.line", 99),
            ("obligation.contract.phase", "projective"),
            ("obligation.dependencies.stdlib_sha256", "f"*64),
            ("obligation.dependencies.worker_sha256", "a"*64),
            ("obligation.subject.artifact_sha256", "0"*64),
            ("obligation.subject.native_request_sha256", "0"*64),
            ("obligation.ir.implementation", 0),
            ("comparison.witness.actual", "1"),
            ("comparison.witness.row", 1),
            ("status", "proved"),
            ("assurance", "kernel_checked"),
            ("proof", {"status": "kernel_checked"}),
        ]:
            changed = deepcopy(original)
            data = changed["result"]
            parent = data
            fields = path.split(".")
            for field in fields[:-1]:
                parent = parent[field]
            parent[fields[-1]] = value
            data["obligation_sha256"] = digest(data["obligation"])
            prior.write_text(json.dumps(changed))
            bad = self.cli("debug", self.root, *flags, f"--replay={prior}", status=1)
            self.assertEqual(bad["result"]["code"], "invalid_replay", path)
        prior.write_text(json.dumps(original))
        for args in [
            ["--entry=main::echo", "--claim=I", "--exact"],
            ["--entry=main::negate", "--claim=Z", "--exact"],
        ]:
            self.assertEqual(self.cli("debug", ROOT, *args, f"--replay={prior}", status=1)
                             ["result"]["code"], "invalid_replay")
        module = self.root / "main.qli"
        module.write_text("\n" + module.read_text())
        self.assertEqual(self.cli("debug", self.root, *flags, f"--replay={prior}", status=1)
                         ["result"]["code"], "invalid_replay")
        expected = original["result"]["obligation_sha256"]
        self.assertEqual(self.cli("debug", self.root, *flags, f"--expect-obligation={expected}",
                                  status=1)["result"]["code"], "stale_subject")
        for option in ("--exact", "--method=direct", "--thinking", "--codex=/absent"):
            self.cli("debug", ROOT, *flags, option, status=2)

    def test_distinguish_other_entry_changes_and_unavailable_mappings(self):
        source = self.root / "main.qli"
        source.write_text(source.read_text() + """
pub unitary fn one(q: Q<Bit>) -> Q<Bit> { h(q) }
pub unitary fn mixed(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) { (x(b), a) }
pub unitary fn both(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) { (h(a), h(b)) }
pub unitary fn ct(a: Q<Bit>, b: Q<Bit>) -> (Q<Bit>, Q<Bit>) { controlled(t)(a, b) }
""")
        for name, value in [("one", "(1/2^1)*sqrt(2)"), ("mixed", "0"), ("both", "(1/2^1)")]:
            result = self.cli("debug", self.root, "--exact", "--claim=I", f"--entry=main::{name}")
            witness = result["result"]["comparison"]["witness"]
            self.assertEqual((witness["kind"], witness["actual"]), ("entry", value))
        self.cli("debug", self.root, "--exact", "--claim=I", "--entry=main::ct", status=1)
        refusal = self.profile("ct", LINE, root=self.root, status=1)
        self.assertEqual(refusal["target"]["outcome"], "unsupported")
        self.assertIsNone(refusal["target_t_count"])
        self.assertGreater(refusal["controls"], 0)
        (self.root / "tests/cost.qlt").write_text(
            "use qli::main::ct; #[test] fn bad() {assert_eq!(cost(ct, clifford_t_line).target_t_count, 0);}")
        failed = self.cli("test", self.root, status=1)["result"]["cases"][0]
        self.assertEqual(failed["outcome"], "unsupported")
        self.assertEqual(failed["subject"], refusal["subject"])
        self.profile("ct", LINE, "--lifetimes", root=self.root, status=2)
        self.profile("ct", "--target=clifford-t", LINE, root=self.root, status=2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("exe", type=Path)
    parser.add_argument("--qptl", type=Path, help="also check and replay Lean proofs in this pinned tree")
    options = parser.parse_args()
    unittest.main(argv=[__file__])
