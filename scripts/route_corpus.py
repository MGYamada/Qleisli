"""Fixed input, observable and profile contracts for the v0.3.5 command comparison.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from dataclasses import dataclass, replace
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CASES = Path("tests/fixtures/authoring_sessions/command-routes-v035")
AFFINE = Path("tests/fixtures/authoring_sessions/affine-ownership-v035")
RECORD = Path(".github/ci/route-matrix.json")
BOOK = Path("docs/src/reference/command-support.md")
R3, WIDE = "R_3", "R_infty"
ENTRY = "main::main"
QLT = "closed-probabilities-f64-v2"
LIFETIMES = "raw-workspace-v1"
FINITE = "finite-logical-v1"
LOGICAL = "hierarchy-logical-v1"
REQUIRED = {"basis", "with_computed", "runtime-if", "ctrl", "affine", "qif", "qmatch", "clean"}
DOMAINS = {R3: "eighth-turn grid", WIDE: "exact dyadic coefficients"}
LIMITS = {
    "project": {"file_bytes": 1 << 20, "project_bytes": 16 << 20, "producer_work": 1_000_000},
    "selected": {"local_modules": 57, "module_bytes": 65536, "source_bytes": 1 << 20,
                 "producer_work": 100_000, "typed_word_bits": 8, "carrier_bits": 6},
    "exact_work": 20_000_000,
    "qlt": {"max_amplitude_cells": 65536, "max_components": 256,
            "max_execution_steps": 1_000_000, "max_qubits": 8,
            "absolute_tolerance": "0.000000000001", "normalization_tolerance": "0.0000000001"},
    "qlt_suite": {"steps": 10_000_000, "output_bits": 8},
    "qcp": {"work": 8192, "workspace_live_wires": 16},
    "doc": {"max_amplitude_cells": 1048576, "max_components": 256,
            "max_execution_steps": 1_000_000, "max_qubits": 16, "max_result_bits": 256,
            "probability_tolerance": 1e-9},
    "comparison": {"absolute_tolerance": 1e-12},
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


def schedule(width, actions, *, scratch=None):
    """Every action in these short fixtures touches the previous action's wires."""
    intervals = [] if scratch is None else [
        dict(first_layer=1, last_layer=3, operation=0, scope_form=scratch, slot=0, wire=width)
    ]
    return dict(data_width=width, logical_actions=actions, dependency_depth=actions,
                peak_live=width + len(intervals), peak_workspace=len(intervals), lifetimes=intervals,
                expected_depth=None, expected_depth_reason="no branch probability model")


def hierarchy(width, gates, **definitions):
    # A tree with D reachable definitions has D-1 calls on these inputs.
    count = sum(definitions.values())
    controls = definitions.get("control", 0)
    return dict(logical_width=width, primitive_operations=len(gates), controls=controls,
                stored_primitive_operations=len(gates), stored_primitives=gates,
                iterations=0, repetitions=0, compact_definitions=count,
                definition_calls=count - 1, stored_definition_counts=definitions,
                entry_source_call_sites=controls)


def phase(k, definition=0):
    return dict(definition=definition, gate="dyadic_phase", j=1, k=k)


def hadamard(definition=0):
    return dict(definition=definition, gate="h", operation=0)


@dataclass(frozen=True)
class Case:
    name: str
    feature: str
    # Distinct equally likely keys, in written result order.
    outcomes: tuple[str, ...]
    verification: str
    logical: dict | None = None
    workspace: dict | None = None
    profile_entry: str = "main::apply"
    word: int = 0

    def source(self):
        if self.feature == "affine":
            return AFFINE / ("attempt-01" if self.outcomes else "counterexample") / "main.qli"
        return CASES / f"{self.name}.qli"

    def probabilities(self):
        return {key: 1 / len(self.outcomes) for key in self.outcomes}

    def qlt(self):
        # Invalid sources must be rejected before this otherwise legal comparison.
        keys = self.outcomes or ("0",)
        width = len(keys[0])
        weights = [int(f"{i:0{width}b}"[::-1] in keys) for i in range(1 << width)]
        return ("use qli::main::main;\nuse qlt::sim::distribution;\n\n#[test]\n"
                "fn checked() {\n"
                f"    assert_close!(probabilities(main), distribution({weights}, {len(keys)}));\n"
                "}\n")

    def markdown(self, source):
        header = dict(id=self.name, edition="2026", expect="run", files=["main.qli"], entry=ENTRY,
                      probabilities=self.probabilities() or {"0": 1.0})
        annotation = json.dumps(header, separators=(",", ":"))
        fence = "```"
        return f"<!-- qlirgo-example {annotation} -->\n{fence}qli\n{source}{fence}\n\n"


RAW = "native-validity"
TYPED = "finite-ordinary-root-v2"
COHERENT = "finite-source-qmatch-context-v5"
WORKSPACE = "finite-source-basis-context-v5"
INSTRUMENT = "producer-consistency"


def correction(width):
    if width == 7:
        return Case("narrow7", "runtime-if", ("0", "1"), TYPED, profile_entry=ENTRY, word=width)
    return Case(f"word{width}", "runtime-if", ("0" * width, "1" + "0" * (width - 1)),
                TYPED, profile_entry=ENTRY, word=width)


# M3 target, separate from the measured v0.3.5 baseline. The pure entry
# applies the table and the first phase. The other seven turns are in main.
MIXED = Case("basis-phase4", "basis+phase-1/16", ("10",), RAW,
             schedule(2, 2), schedule(2, 2))


# The independent references are fixed before selecting any command.
CORPUS = (
    Case("basis", "basis", ("0000", "1011", "0101", "1110"), RAW,
         schedule(2, 1), schedule(2, 1)),
    Case("computed", "with_computed", ("1",), TYPED,
         schedule(1, 3, scratch="structural_xor"), schedule(1, 3, scratch="structural_xor")),
    Case("wrapped", "with_computed", ("1",), TYPED,
         schedule(1, 3, scratch="xor_table"), schedule(1, 3, scratch="xor_table"), "main::wrapped"),
    Case("if", "runtime-if", ("00", "11"), TYPED, profile_entry=ENTRY),
    Case("qif-named", "qif", ("01", "10"), COHERENT, profile_entry=ENTRY),
    Case("qif-block", "qif", ("01", "10"), COHERENT, profile_entry=ENTRY),
    Case("qmatch", "qmatch", ("01", "10"), COHERENT, profile_entry=ENTRY),
    Case("clean", "clean", ("1",), WORKSPACE, profile_entry=ENTRY),
    *(correction(width) for width in (6, 7, 8, 9)),
    Case("ctrl", "ctrl", ("000", "111"), RAW,
         hierarchy(2, [hadamard(), phase(1, 1), hadamard(8)],
                   control=1, dyadic_phase=1, leaf=2, rewire=10, sequence=10),
         schedule(2, 3)),
    *(Case(name, "ctrl", ("0", "1"), RAW, hierarchy(1, [hadamard()], leaf=1, sequence=1), schedule(1, 1))
      for name in ("plain", "unused")),
    *(Case(f"phase{k}", f"phase-1/{1 << k}", ("1",), INSTRUMENT,
           hierarchy(1, [phase(k)], dyadic_phase=1, rewire=1, sequence=2), schedule(1, 1)) for k in (3, 4)),
    Case("affine", "affine", ("0",), TYPED, profile_entry=ENTRY),
    Case("double-move", "affine", (), "ownership", profile_entry=ENTRY),
)


@dataclass(frozen=True)
class Profile:
    key: str
    route: str
    domain: str
    command: str
    flags: tuple[str, ...] = ()

    def stage(self):
        if self.route == "qcp":
            return "workspace" if "--lifetimes" in self.flags else "logical"
        return {"check": "check", "run": "execution", "test": "probabilities",
                "doc": "example"}[self.command]

    def args(self, case=None):
        if self.route == "doc":
            return ["doc", "--test", "examples.md", "--format=json"]
        if self.route == "entry":
            subject = [f"--entry={ENTRY}", "--module=main=main.qli"]
        elif self.route == "qcp":
            subject = [".", "--entry=" + (case.profile_entry if case else "{profile_entry}")]
        else:
            subject = ["."]
        return [self.command, *subject, *self.flags, "--format=json"]

    def exclusion(self, case):
        # An invalid source is a rejection control even on a profiler. Its
        # source check must fail before any metric-specific refusal.
        if not case.outcomes:
            return None
        if self.route == "qcp" and case.profile_entry == ENTRY:
            return "Measurement has no pure unitary or straight-line workspace metric."
        if self.domain == R3 and case.name in ("phase4", MIXED.name):
            return "A sixteenth turn is outside the exact eighth-turn grid."
        if self.route in ("entry", "qlt", "doc"):
            if case.word > LIMITS["selected"]["typed_word_bits"]:
                return "Word exceeds eight typed bits and the result exceeds six carrier bits."
            if case.word and len(case.outcomes[0]) > LIMITS["selected"]["carrier_bits"]:
                return "The result exceeds the six-bit ordinary carrier."
        return None


# The explicit hierarchy probe checks the alternative suggested by the project
# diagnostic on the same instrument. Only the phase rows return one Bits word.
PROFILES = (
    *(Profile(f"{route}-{command}-{domain}", route, domain, command,
              (f"--paradigm={domain}",) + (("--ir-profile=auto",) if route == "entry" else ()))
      for domain in (R3, WIDE) for route in ("project", "entry") for command in ("check", "run")),
    *(Profile(f"project-entry-{domain}", "project", domain, "check", ("--entry-only", f"--paradigm={domain}"))
      for domain in (R3, WIDE)),
    Profile("qlt", "qlt", R3, "test"),
    Profile("qcp", "qcp", R3, "profile"),
    Profile("qcp-wide", "qcp", WIDE, "profile", ("--paradigm=R_infty",)),
    Profile("lifetimes", "qcp", R3, "profile", ("--lifetimes",)),
    Profile("doc", "doc", R3, "doc"),
)
PHASE_PROFILES = (
    Profile("hierarchy", "entry", WIDE, "run", ("--ir-profile=hierarchy", "--paradigm=R_infty")),
)


def profiles(case):
    if case == MIXED:
        # A source program must work without selecting a representation.
        return tuple(replace(p, flags=tuple(f for f in p.flags if not f.startswith("--ir-profile=")))
                     for p in PROFILES)
    return PROFILES + (PHASE_PROFILES if case.name in ("phase3", "phase4") else ())


def scope(root, *, mixed=False):
    """Include wrapper bytes, expected measurements, profile flags and all exclusions in the diff."""
    rows = {}
    commands = profiles(MIXED) if mixed else PROFILES + PHASE_PROFILES
    if len({p.key for p in commands}) != len(commands):
        raise ValueError("duplicate command profile")
    manifest = (root / CASES / "Qlirgo.toml").read_bytes()
    for case in (MIXED,) if mixed else CORPUS:
        path = case.source()
        if case.profile_entry != ENTRY and not (case.logical and case.workspace):
            raise ValueError(f"{case.name}: pure operation missing QCP expectation")
        if (root / path.parent / "Qlirgo.toml").read_bytes() != manifest:
            raise ValueError(f"{case.name}: different source manifest")
        source = (root / path).read_bytes().decode()
        if not source.endswith("\n") or "\r" in source or case.name in rows:
            raise ValueError(f"{case.name}: noncanonical or duplicate input")
        rows[case.name] = dict(
            feature=case.feature, required=case == MIXED or case.feature in REQUIRED, source=path.as_posix(),
            sha256=sha256(source.encode()), verification=case.verification, word=case.word,
            qlt_sha256=sha256(case.qlt().encode()), doc_sha256=sha256(case.markdown(source).encode()),
            expectation=case.probabilities() or "ownership", profile_entry=case.profile_entry,
            logical=case.logical, workspace=case.workspace,
            applicable={p.key: p.exclusion(case) or True for p in profiles(case)},
        )
    return dict(edition="2026", entry=ENTRY, domains=DOMAINS, limits=LIMITS,
                manifest_sha256=sha256(manifest),
                profiles={p.key: dict(route=p.route, domain=p.domain, stage=p.stage(),
                                      argv=["qlirgo" if p.route == "doc" else "qleisli", *p.args()])
                          for p in commands},
                fixtures=rows)
