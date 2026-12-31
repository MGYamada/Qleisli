#!/usr/bin/env python3
"""Measure the independently selected v0.3.6 source pair on three native hosts.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_v036_requirements as criteria
from native_measurement import Measurement

PROFILE = Measurement(criteria)


if __name__ == "__main__":
    [_, action] = sys.argv
    PROFILE.main(action)
