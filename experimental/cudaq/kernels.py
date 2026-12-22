"""Fixed CUDA-Q kernels. Only numeric operands cross the kernel boundary."""
# Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
import cudaq


# Keep these codes aligned with the dispatch below. CUDA-Q compiles the
# functions from their AST, so the comparisons use integer literals.
OPCODES = {
    "h": 1, "cx": 2, "x": 3, "z": 4, "s": 5, "t": 6, "swap": 7,
    "ccx": 8, "ch": 9, "cz": 10, "cs": 11, "ct": 12,
    "measure": 13, "reset": 14, "and": 15, "xor": 16, "copy": 17,
}


@cudaq.kernel
def trajectory(width: int, copies: int, code: list[int],
               slots: int, outputs: list[int]) -> list[bool]:
    q = cudaq.qvector(width * copies)
    bits = [False for _ in range(slots * copies)]
    for copy in range(copies):
        bits[copy * slots + 1] = True
    for i in range(0, len(code), 5):
        for copy in range(copies):
            offset = copy * width
            base = copy * slots
            if bits[base + code[i + 4]]:
                op = code[i]
                a = code[i + 1]
                b = code[i + 2]
                c = code[i + 3]
                if op == 1:
                    h(q[offset + a])
                elif op == 2:
                    x.ctrl(q[offset + a], q[offset + b])
                elif op == 3:
                    x(q[offset + a])
                elif op == 4:
                    z(q[offset + a])
                elif op == 5:
                    s(q[offset + a])
                elif op == 6:
                    t(q[offset + a])
                elif op == 7:
                    swap(q[offset + a], q[offset + b])
                elif op == 8:
                    x.ctrl([q[offset + a], q[offset + b]], q[offset + c])
                elif op == 9:
                    h.ctrl(q[offset + a], q[offset + b])
                elif op == 10:
                    z.ctrl(q[offset + a], q[offset + b])
                elif op == 11:
                    s.ctrl(q[offset + a], q[offset + b])
                elif op == 12:
                    t.ctrl(q[offset + a], q[offset + b])
                elif op == 13:
                    bits[base + b] = mz(q[offset + a])
                elif op == 14:
                    reset(q[offset + a])
                elif op == 15:
                    bits[base + c] = bits[base + a] and bits[base + b]
                elif op == 16:
                    bits[base + c] = bits[base + a] != bits[base + b]
                elif op == 17:
                    bits[base + b] = bits[base + a]
    return [bits[k] for k in outputs]


@cudaq.kernel
def terminal_clifford(width: int, copies: int, code: list[int]):
    # A single register and one terminal measurement for all copies. Used
    # only for a fixed Clifford prefix with a known output projection.
    q = cudaq.qvector(width * copies)
    for copy in range(copies):
        offset = copy * width
        for i in range(0, len(code), 5):
            op = code[i]
            a = offset + code[i + 1]
            b = offset + code[i + 2]
            if op == 1:
                h(q[a])
            elif op == 2:
                x.ctrl(q[a], q[b])
            elif op == 3:
                x(q[a])
            elif op == 4:
                z(q[a])
            elif op == 5:
                s(q[a])
            elif op == 7:
                swap(q[a], q[b])
            elif op == 10:
                z.ctrl(q[a], q[b])
    mz(q)
