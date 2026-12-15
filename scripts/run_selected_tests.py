#!/usr/bin/env python3
"""Require a positive pass count for a selected Rust suite without a native gate.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import subprocess
import sys

from run_kernel_tests import require_passed


def main(command):
    if not command:
        raise SystemExit("supply a cargo test command")
    result = subprocess.run(command, stdout=subprocess.PIPE, text=True, errors="replace")
    print(result.stdout, end="")
    if result.returncode:
        return result.returncode if result.returncode > 0 else 1
    try:
        require_passed(result.stdout.splitlines(), command)
    except ValueError as error:
        print(error, file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
