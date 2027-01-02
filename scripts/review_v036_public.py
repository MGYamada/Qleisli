#!/usr/bin/env python3
"""Review v0.3.6 public observations offline before independent qlirgo authentication.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_v035_candidate import main
from v036_public_trial import PROFILE


if __name__ == "__main__":
    main(published=True, profile=PROFILE)
