#!/usr/bin/env python3
"""Check original v0.3.6 candidate observations and propose an independent review.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_v035_candidate import main
from v036_candidate import PROFILE


if __name__ == "__main__":
    main(profile=PROFILE)
