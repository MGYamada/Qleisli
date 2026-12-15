#!/usr/bin/env python3
"""Exercise structural phase conversion in the staged GMP-free support crate.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from pathlib import Path
import subprocess
import tempfile

from check_distribution import extract_checked
from run_kernel_tests import run_selected
from stage_qlirgo_support import ROOT, support_files

PHASE_TEST = "interchange::hierarchical::execution::tests::the_support_build_converts_structural_phases_without_gmp"


def check(root, commit):
    files, _ = support_files(root, commit)
    with tempfile.TemporaryDirectory(prefix="qleisli-tooling-test-") as temporary:
        stage = Path(temporary) / "support"
        extract_checked(files, stage)
        # Cargo --lib selects this test harness even though automatic library
        # tests are disabled in the package manifest. Shared unit tests need
        # include_bytes! inputs at compile time. Never package this test tree.
        (stage / "tests").mkdir()
        (stage / "tests/fixtures").symlink_to((root / "tests/fixtures").resolve(strict=True),
                                              target_is_directory=True)
        command = ["cargo", "test", "--frozen", "--lib", PHASE_TEST, "--", "--exact"]
        result = run_selected(command, cwd=stage, stdout=subprocess.PIPE, text=True, check=True)
        print(result.stdout, end="")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--commit", required=True)
    check(ROOT, parser.parse_args().commit)
