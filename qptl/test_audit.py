"""Run the compiled declaration audit and its isolated negative regression.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""

import os
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
LEAN = ["lean", "-DwarningAsError=true"]


def check_rinf_scalar_mirror(kernel: Path):
    def mirrored_block(path):
        source = path.read_text(encoding="utf-8")
        begin = "-- BEGIN QPTL RInfScalar mirror\n"
        end = "-- END QPTL RInfScalar mirror\n"
        if source.count(begin) != 1 or source.count(end) != 1:
            raise SystemExit(f"{path}: expected one marked RInfScalar mirror")
        _, _, after_begin = source.partition(begin)
        body, found, _ = after_begin.partition(end)
        if not found or not body.strip():
            raise SystemExit(f"{path}: missing RInfScalar mirror content")
        return body

    if mirrored_block(kernel) != mirrored_block(ROOT / "QPTL/RInfScalar.lean"):
        raise SystemExit("QPTL's RInfScalar mirror differs from the production Lean definitions")


def check_runtime_scalar_denotation(kernel: Path):
    repository = ROOT.parent
    with tempfile.TemporaryDirectory(prefix="qptl-runtime-scalar-") as directory:
        scratch = Path(directory)
        compiled = scratch / "QleisliKernel/RInfScalar.olean"
        compiled.with_suffix("").mkdir(parents=True)
        subprocess.run(
            [*LEAN, "-R", "lean-kernel", "-o", str(compiled), str(kernel.relative_to(repository))],
            cwd=repository, check=True,
        )
        search = [str(scratch)]
        if existing := os.environ.get("LEAN_PATH"):
            search.append(existing)
        environment = os.environ | {"LEAN_PATH": os.pathsep.join(search)}
        for module in ("WidePhase", "PhaseComputation"):
            source = kernel.with_suffix("") / f"{module}.lean"
            output = compiled.with_suffix("") / f"{module}.olean"
            subprocess.run(
                [*LEAN, "-R", "lean-kernel", "-o", str(output),
                 str(source.relative_to(repository))],
                cwd=repository, env=environment, check=True,
            )
        model_dir = Path("research/rinf-scalar-proof")
        for module in ("ScalarModel",):
            subprocess.run(
                [*LEAN, "-R", str(model_dir), "-o", str(scratch / f"{module}.olean"),
                 str(model_dir / f"{module}.lean")],
                cwd=repository, env=environment, check=True,
            )
        proof_dir = Path("research/rinf-scalar-denotation")
        subprocess.run(
            [*LEAN, "-R", str(proof_dir), "-o", str(scratch / "CanonicalRuntime.olean"),
             str(proof_dir / "CanonicalRuntime.lean")],
            cwd=repository, env=environment, check=True,
        )
        for module in ("LegacyR3", "WideRuntime"):
            subprocess.run(
                [*LEAN, str(proof_dir / f"{module}.lean")],
                cwd=repository, env=environment, check=True,
            )


def main():
    kernel = ROOT.parent / "lean-kernel/QleisliKernel/RInfScalar.lean"
    if kernel.is_file():
        check_rinf_scalar_mirror(kernel)
        check_runtime_scalar_denotation(kernel)
    subprocess.run([*LEAN, "Audit.lean"], cwd=ROOT, check=True)
    with tempfile.TemporaryDirectory(prefix="qptl-audit-") as directory:
        scratch = Path(directory)
        probe = scratch / "QPTLTests.lean"
        probe.write_text(
            "import QPTL\n"
            "namespace AuditProbe\n"
            "private axiom forbidden : True\n"
            "theorem dependsOnForbidden : True := forbidden\n"
            "end AuditProbe\n",
            encoding="utf-8",
        )
        subprocess.run(
            [*LEAN, "-o", str(probe.with_suffix(".olean")), str(probe.relative_to(scratch))],
            cwd=scratch,
            check=True,
        )
        search = [str(scratch)]
        if existing := os.environ.get("LEAN_PATH"):
            search.append(existing)
        result = subprocess.run(
            [*LEAN, "Audit.lean"],
            cwd=ROOT,
            env=os.environ | {"LEAN_PATH": os.pathsep.join(search)},
            capture_output=True,
            text=True,
            check=False,
        )
        output = result.stdout + result.stderr
        if result.returncode == 0 or "AuditProbe.forbidden" not in output or not (
            "QPTL project axiom" in output or "depends on forbidden axiom" in output
        ):
            raise SystemExit(f"Negative QPTL audit did not reject the private axiom:\n{output}")
        print("QPTL audit rejected the private project axiom")


if __name__ == "__main__":
    main()
