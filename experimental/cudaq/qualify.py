"""Exercise emitted GHZ circuits and report widths separately for one IR and copies."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import argparse
import hashlib
import itertools
import json
import platform
import resource
import sys
import tempfile
import time
from pathlib import Path
from subprocess import CalledProcessError

from cases import emit, ghz
from lower import lower, read_artifact
from simulate import positive, simulate


def require(condition, message):
    if not condition:
        raise ValueError(message)


def check_ghz(data, width, copies, shots):
    total = width * copies
    require(data["qubits"] == total, "allocation mismatch")
    counts = data["counts"]
    require(data["shots"] == sum(counts.values()) == shots, "shot count mismatch")
    masks = [0] * copies
    for key, count in counts.items():
        require(len(key) == total and count > 0, "invalid key width or count")
        for j in range(copies):
            group = key[j * width:(j + 1) * width]
            require(group in ("0" * width, "1" * width), "broken GHZ correlation")
            masks[j] <<= count
            if group[0] == "1":
                masks[j] |= (1 << count) - 1
    ones = [m.bit_count() for m in masks]
    disagreements = [(a ^ b).bit_count() for a, b in itertools.combinations(masks, 2)]
    require(all(abs(k / shots - .5) < .10 for k in ones + disagreements),
            "biased or correlated copies")
    return dict(ones_range=[min(ones), max(ones)], pairs=len(disagreements),
                xor_range=[min(disagreements), max(disagreements)] if disagreements else None)


def record(path, width, copies, info):
    info["stage"] = "recheck"
    info["sha256"] = hashlib.sha256(path.read_bytes()).hexdigest()
    info["bytes"] = path.stat().st_size
    doc = read_artifact(path)
    info["stage"] = "lower"
    tape = lower(doc, "stim")
    require(tape.width == width and len(tape.outputs) == width, "IR width mismatch")
    prefix, projection = tape.terminal()
    require(projection == list(range(width)), "GHZ readout order mismatch")
    require(prefix == [("h", 0, 0, 0, 1)] + [
        ("cx", 0, i, 0, 1) for i in range(1, width)], "unexpected GHZ preparation")
    info.update(simultaneous_width=width * copies, stride=width,
                gates_before_measurement=len(prefix) * copies, stage="execute")
    result = simulate(tape, copies, 2048, False)
    info.update(simulator=result["simulator"], stage="measure")
    info.update(check_ghz(result, width, copies, 2048))
    info.update(stage="pass")


def measure(folder, width, copies, path=None):
    info = dict(width=width, copies=copies, target="stim", shots=2048, stage="emit")
    start = time.monotonic()
    try:
        if path is None:
            path = emit(folder, f"ghz{width}", ghz(width))
        record(path, width, copies, info)
    except CalledProcessError as exc:
        message = exc.stderr.decode(errors="replace").replace(str(folder.resolve()), "<work>")
        info["error"] = message.replace(str(folder), "<work>")[:500]
    except Exception as exc:
        info["error"] = str(exc)[:500]
    info["seconds"] = round(time.monotonic() - start, 3)
    info["process_peak_rss_bytes"] = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * (
        1 if sys.platform == "darwin" else 1024)
    print(json.dumps(info), flush=True)
    return info, path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--target", required=True, choices=["stim"])
    parser.add_argument("--search-to", type=positive, default=100,
                        help="experiment search ceiling, not a simulator limit")
    args = parser.parse_args()
    if args.search_to < 100:
        parser.error("the width study starts with GHZ(100)")
    import cudaq
    print(json.dumps(dict(os=platform.platform(), python=platform.python_version(),
                          cudaq=cudaq.__version__)), flush=True)
    with tempfile.TemporaryDirectory() as workspace:
        folder = Path(workspace)
        first, path = measure(folder, 100, 1)
        require(first["stage"] == "pass", "single GHZ(100) failed")
        for copies in (10, 100):
            info, _ = measure(folder, 100, copies, path)
            require(info["stage"] == "pass" and info["sha256"] == first["sha256"],
                    f"replication failed at {copies} copies")
        low = emitted = 100
        high = None
        while low < args.search_to and (high is None or high - low > 1):
            width = min(2 * low, args.search_to) if high is None else (low + high) // 2
            trial, _ = measure(folder, width, 1)
            if trial["stage"] != "emit":
                emitted = max(emitted, width)
            if trial["stage"] == "pass":
                low = width
            elif trial["stage"] == "emit" and "limit" in trial["error"].lower():
                high = width
            else:
                raise RuntimeError(f"unexpected {trial['stage']} failure at {width}")
        print(json.dumps(dict(single_ir_max_tested_pass=low, max_emitted=emitted,
                              next_refusal=high, search_to=args.search_to)))


if __name__ == "__main__":
    main()
