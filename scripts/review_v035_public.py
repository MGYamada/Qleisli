#!/usr/bin/env python3
"""Review public v0.3.5 observations offline against the signed tag and all seven downloads.

Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from review_v035_candidate import main

if __name__ == "__main__":
    main(published=True)
