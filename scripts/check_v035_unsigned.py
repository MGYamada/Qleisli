#!/usr/bin/env python3
"""Compare the unsigned v0.3.5 host archives with the reviewed selection."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_unsigned_hosts as hosts


def verify(directory, expected):
    return hosts.verify(directory, expected, "0.3.5")


if __name__ == "__main__":
    hosts.main("0.3.5")
