"""Experimental, untrusted QIRF2 simulator with no compatibility guarantee."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import argparse
from collections import Counter
import json
import os
from pathlib import Path
import sys

from lower import lower, read_artifact


SIMULATORS = {"stim": "stim", "qpp-cpu": "qpp", "nvidia": "custatevec_fp32"}


def positive(text):
    value = int(text)
    if value <= 0:
        raise argparse.ArgumentTypeError("expected a positive integer")
    return value


def select(cudaq, target):
    if target not in SIMULATORS or not cudaq.has_target(target):
        raise ValueError(f"CUDA-Q target {target} unavailable on this host")
    cudaq.set_target(target)
    actual = cudaq.get_target()
    if (actual.name, actual.simulator) != (target, SIMULATORS[target]):
        raise ValueError(f"requested {target}, got {actual.name}/{actual.simulator}")
    return actual.simulator


def capacity(target, width):
    # Reject impossible dense allocations before the SDK attempts them.
    if width <= 0:
        raise ValueError("no quantum register to simulate")
    if target != "stim":
        size = 16 if target == "qpp-cpu" else 8
        limit = sys.maxsize
        if target == "qpp-cpu" and hasattr(os, "sysconf"):
            try:
                memory = os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")
                if memory > 0:
                    limit = min(limit, memory)
            except (OSError, ValueError):
                pass
        if width >= (limit // size).bit_length():
            raise ValueError(f"{target}: insufficient address space or memory for "
                             f"{width} state-vector axes")


def encode(instructions, codes):
    return [n for name, a, b, c, guard in instructions for n in (codes[name], a, b, c, guard)]


def collect(rows, length, shots, include):
    counts = Counter()
    samples = [] if include else None
    for row in rows:
        if len(row) != length:
            raise ValueError("unexpected CUDA-Q output width")
        if any(bit not in (0, 1) for bit in row):
            raise ValueError("non-binary CUDA-Q measurement")
        key = "".join("1" if bit else "0" for bit in row)
        counts[key] += 1
        if include:
            samples.append(key)
    if sum(counts.values()) != shots:
        raise ValueError("incomplete CUDA-Q shot sequence")
    return counts, samples


def simulate(tape, copies, shots, include_shots):
    import cudaq
    from kernels import OPCODES, terminal_clifford, trajectory

    width = tape.width * copies
    capacity(tape.target, width)
    simulator = select(cudaq, tape.target)
    terminal = tape.terminal() if tape.target == "stim" and not include_shots else None
    samples = None
    if terminal:
        gates, axes = terminal
        projection = [i * tape.width + a for i in range(copies) for a in axes]
        direct = projection == list(range(width))
        raw = cudaq.sample(terminal_clifford, tape.width, copies, encode(gates, OPCODES),
                           explicit_measurements=True, shots_count=shots)
        counts = Counter()
        for key, count in raw.items():
            if len(key) != width or set(key) - {"0", "1"} or count <= 0:
                raise ValueError("invalid CUDA-Q measurement")
            counts[key if direct else "".join(key[i] for i in projection)] += count
        if sum(counts.values()) != shots:
            raise ValueError("incomplete CUDA-Q counts")
    else:
        outputs = [i * tape.slots + bit for i in range(copies) for bit in tape.outputs]
        # A non-void return is required even for a Unit result.
        rows = cudaq.run(trajectory, tape.width, copies, encode(tape.instructions, OPCODES),
                         tape.slots, outputs or [0], shots_count=shots)
        if not outputs:
            rows = ([] for _ in rows)
        counts, samples = collect(rows, len(outputs), shots, include_shots)
    result = dict(experimental=True, trusted=False, target=tape.target, simulator=simulator,
                  qubits=width, copies=copies, shots=shots, counts=counts)
    if samples is not None:
        result["samples"] = samples
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("artifact", type=Path, help="file written by qleisli emit-ir")
    parser.add_argument("--target", required=True, choices=SIMULATORS)
    parser.add_argument("--shots", type=positive, default=1024)
    parser.add_argument("--copies", type=positive, default=1,
                        help="independent concurrent copies of this IR in one kernel")
    parser.add_argument("--include-shots", action="store_true")
    args = parser.parse_args()
    stage = "checking input"
    try:
        doc = read_artifact(args.artifact)
        stage = "lowering"
        tape = lower(doc, args.target)
        stage = "execution"
        result = simulate(tape, args.copies, args.shots, args.include_shots)
        print(json.dumps(result, separators=(",", ":")))
    except Exception as exc:
        print(f"experimental CUDA-Q ({args.target}, {stage}): {exc}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
