"""Exercise the compiled QPTL application audit and a private negative probe.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib


ROOT = Path(__file__).resolve().parent
AUDIT = ROOT / "QleisliApplicationAudit.lean"
LEAN = ["lean", "-DwarningAsError=true"]


def main():
    package = tomllib.loads((ROOT / "lakefile.toml").read_text())
    libraries = {library["name"] for library in package["lean_lib"]}
    if AUDIT.stem not in libraries or set(package["defaultTargets"]) != libraries:
        raise SystemExit("The application audit and libraries must be default build targets")
    expected = set()
    for parent, dirs, files in os.walk(ROOT):
        dirs[:] = [name for name in dirs if name != ".lake"]
        for name in files:
            path = Path(parent) / name
            if path.suffix == ".lean" and path != AUDIT:
                expected.add(".".join(path.relative_to(ROOT).with_suffix("").parts))
    result = subprocess.run([*LEAN, AUDIT.name], cwd=ROOT, text=True, check=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    audited = {line.removeprefix("application-module ") for line in result.stdout.splitlines()
               if line.startswith("application-module ")}
    if audited != expected or not (libraries - {AUDIT.stem}) <= audited:
        raise SystemExit(f"Application module inventory mismatch: {sorted(audited ^ expected)}")

    with tempfile.TemporaryDirectory(prefix="qleisli-application-audit-") as directory:
        scratch = Path(directory)
        # Compile a complete shadow copy. Keep the actual audit and the
        # original module's dependencies, definitions and namespace intact.
        probe = scratch / "ProtectedClean.lean"
        probe.write_text(
            (ROOT / probe.name).read_text() + "\n"
            "namespace OutsideApplicationNamespaces\n"
            "private axiom forbidden : True\n"
            "theorem usesForbidden : True := forbidden\n"
            "end OutsideApplicationNamespaces\n"
        )
        subprocess.run([*LEAN, "-o", str(probe.with_suffix(".olean")), str(probe.relative_to(scratch))],
                       cwd=scratch, check=True)
        # Resolve the probe first without editing the production search path.
        search = [str(scratch)]
        if existing := os.environ.get("LEAN_PATH"):
            search.append(existing)
        failed = subprocess.run([*LEAN, AUDIT.name], cwd=ROOT, text=True, capture_output=True,
                                env=os.environ | {"LEAN_PATH": os.pathsep.join(search)})
        output = failed.stdout + failed.stderr
        if failed.returncode == 0 or "OutsideApplicationNamespaces.forbidden" not in output or not (
                "application project axiom" in output or "depends on forbidden axiom" in output):
            raise SystemExit(f"Expected rejection of the private application axiom:\n{output}")
        print("QPTL application audit rejected the private project axiom")


if __name__ == "__main__":
    main()
