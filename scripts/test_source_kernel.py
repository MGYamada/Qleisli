#!/usr/bin/env python3
"""Small public source/native coverage, including libraries and unused bodies.
Curated migration regressions, not an algorithm-authoring benchmark.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import json
import os
from pathlib import Path
from current_source_fixtures import current_source_fixture, current_source_project
import shlex
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
BINARY = Path(os.environ.get('QLEISLI_BIN', ROOT/'target/debug/qleisli')).resolve()
KERNEL = Path(os.environ.get('QLEISLI_KERNEL', ROOT/'lean-kernel/.lake/build/bin/qleisli-kernel')).resolve()
FIXTURE = ROOT/'tests/fixtures/verification_v029'


class SourceKernel(unittest.TestCase):
    def run_cli(self, action, source, kernel=None, *flags):
        command = [str(BINARY), action, str(source), '--format=json', *flags]
        if action == 'verify-ir':
            command.append('--edition=2026')
        if kernel:
            command.append(f'--lean-kernel={kernel}')
        result = subprocess.run(command, capture_output=True, timeout=90, cwd=ROOT)
        document = json.loads(result.stdout)
        self.assertEqual(document['outcome'], 'ok' if result.returncode == 0 else 'error')
        return result.returncode, document

    def test_library_without_entry_checks_with_native_kernel(self):
        for source in ['library', 'project', 'generic']:
            project = current_source_project(FIXTURE/source)
            legacy = self.run_cli('check', project)
            selected = self.run_cli('check', project, KERNEL)
            self.assertEqual(legacy, selected)
            self.assertEqual(selected[0], 0)

    def test_retained_evidence_examples_execute_with_native_handles(self):
        # Independent expected outcomes from the examples' authored contracts.
        # Keep the source-generated DAG and source table intact (#277).
        expected = {
            'function_contracts': [True, False, True],
            'operation_contracts': [True, True],
            'operation_algorithms': [True, False, False, True],
            'iterative_phase_estimation': [True, False, False, True],
        }
        with tempfile.TemporaryDirectory(prefix='qleisli-native-evidence-') as tmp:
            for name, bits in expected.items():
                with self.subTest(example=name):
                    source = ROOT/'examples'/name
                    artifact = Path(tmp)/f'{name}.qirf'
                    code, _ = self.run_cli('emit-ir', source, KERNEL, f'--output={artifact}')
                    self.assertEqual(code, 0)
                    data = json.loads(artifact.read_bytes())
                    self.assertGreater(len(data['programs']), 1)
                    self.assertTrue(data['evidence'])
                    self.assertTrue(data['sources'])
                    self.assertEqual(self.run_cli('verify-ir', artifact, KERNEL)[0], 0)
                    code, result = self.run_cli('run', source, KERNEL)
                    self.assertEqual(code, 0)
                    distribution = result['result']['distribution']
                    probability = sum(row['probability'] for row in distribution if row['bits'] == bits)
                    self.assertAlmostEqual(probability, 1.0, delta=1e-12)

    def test_unused_body_native_rejection_blocks_every_source_action(self):
        # Interpose a rejection for the unused one-bit body with two T calls.
        # The shim forwards every other request to the real kernel.
        with tempfile.TemporaryDirectory(prefix='qleisli-source-gate-') as tmp:
            tmp = Path(tmp)
            shim = tmp/'kernel'
            shim.write_text(f'#!{sys.executable}\n' + '''import hashlib, json, struct, subprocess, sys
data = sys.stdin.buffer.read()
if sys.argv[1:] == ['--verify-request-stream']:
    assert not data
    print('{"format":"qleisli.kernel-result","version":1,"profile":"phase256-word-v1",'
          '"accepted":false,"code":"usage","stage":"usage"}')
    sys.exit(2)
assert sys.argv[1:] == ['--verify-request']
assert data[:4] == b'QLR1'
version_size, selector_size = struct.unpack_from('<2I', data, 8)
packet = data[16 + version_size + selector_size:]
assert packet[:4] == b'QLV3'
assert int.from_bytes(packet[4:8], 'little') == 2026
inner_size = int.from_bytes(packet[12:16], 'little')
inner = packet[28:28+inner_size]
assert inner[:4] == b'QLV1'
size = int.from_bytes(inner[4:8], 'little')
artifact = json.loads(inner[12:12+size])
ops = artifact['programs'][artifact['root']]['operations']

def phase_step(op):
    if op['tag'] != 'apply_unitary' or len(op['steps']) != 1:
        return False
    step, = op['steps']
    action = step['action']
    if step['controls'] or action.get('indices') != [0]:
        return False
    if action['tag'] == 'monomial':
        return action['permutation'] == [0, 1] and action['phases'] == [0, 1]
    if action['tag'] == 'contract' and not action['adjoint']:
        identity = artifact['evidence'][action['evidence']]['identity']
        return identity['implementation'] == identity['specification'] == 'main::wrapped_gate'
    return False

if len(ops) == 2 and all(phase_step(op) for op in ops) and ops[0]['output'] == ops[1]['input']:
    print('qleisli.native-result 4', hashlib.sha256(data).hexdigest(), 'error', 'contract', sep='\\n')
    sys.exit(1)
result = subprocess.run(''' + repr([str(KERNEL)]) + ''' + sys.argv[1:], input=data, capture_output=True)
sys.stdout.buffer.write(result.stdout)
sys.exit(result.returncode)
''')
            shim.chmod(0o700)
            for source in ['project', 'generic']:
                project = current_source_fixture(FIXTURE/source)
                for action, flags in [('check', []), ('run', []),
                                      ('sample', ['--shots=2', '--seed=5']),
                                      ('emit-ir', [f'--output={tmp / f"{source}-ordinary.qirf"}'])]:
                    with self.subTest(action=action):
                        self.assertEqual(self.run_cli(action, project, None, *flags)[0], 0)
                        # The ordinary emit created its output; use another target.
                        selected_flags = [f'--output={tmp / f"{source}-blocked.qirf"}'] if action == 'emit-ir' else flags
                        code, document = self.run_cli(action, project, shim, *selected_flags)
                        self.assertNotEqual(code, 0)
                        self.assertIsNone(document['result'])
                        diagnostic = document['diagnostics'][0]
                        self.assertEqual(diagnostic['code'], 'invalid_ir')
                        self.assertIn('contract:', diagnostic['message'])
                        self.assertIn('unused_phase', diagnostic['message'])
                self.assertFalse((tmp/f'{source}-blocked.qirf').exists())

    @unittest.skipUnless(os.name == 'posix', 'project request streams use Unix nonblocking pipes')
    def test_project_stream_rolls_over_after_256_requests(self):
        with tempfile.TemporaryDirectory(prefix='qleisli-stream-rollover-') as tmp:
            project = Path(tmp) / 'project'
            project.mkdir()
            (project / 'Qargo.toml').write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
            declarations = [
                f"pub unitary fn retained{i}(q: Q<Bit>) -> Q<Bit> {{ q }}" for i in range(260)
            ]
            (project / 'main.qli').write_text('\n'.join(declarations + ['observe fn main() -> Bit { 0 }', '']))
            calls, shim = Path(tmp) / 'calls', Path(tmp) / 'kernel'
            shim.write_text('#!/bin/sh\n'
                            f'printf "%s\\n" "$1" >> {shlex.quote(str(calls))}\n'
                            f'exec {shlex.quote(str(KERNEL))} "$@"\n')
            shim.chmod(0o700)
            output = Path(tmp) / 'result.qirf'
            code, _ = self.run_cli('emit-ir', project, shim, f'--output={output}')
            self.assertEqual(code, 0)
            self.assertTrue(output.is_file())
            # Empty capability probe, 256 decisions, then a second worker.
            self.assertEqual(calls.read_text().splitlines(), ['--verify-request-stream'] * 3)

    @unittest.skipUnless(os.name == 'posix', 'project request streams use Unix nonblocking pipes')
    def test_stream_disagreement_or_failed_close_blocks_output(self):
        project = current_source_project(FIXTURE/'project')
        with tempfile.TemporaryDirectory(prefix='qleisli-stream-gate-') as tmp:
            folder = Path(tmp)
            for fault, message in [
                ('digest', 'request identity differs'),
                ('status', 'returned acceptance'),
                ('close', 'did not close cleanly'),
            ]:
                with self.subTest(fault=fault):
                    shim, calls = folder/fault, folder/f'{fault}.calls'
                    shim.write_text(f'#!{sys.executable}\n'
                                    f'kernel, fault, calls = {str(KERNEL)!r}, {fault!r}, {str(calls)!r}\n' + r'''
import struct, subprocess, sys

with open(calls, 'a') as log:
    print(sys.argv[1], file=log)
assert sys.argv[1:] == ['--verify-request-stream']
header = sys.stdin.buffer.read(4)
if not header:
    sys.exit(0)
while header:
    size, = struct.unpack('<I', header)
    packet = sys.stdin.buffer.read(size)
    assert len(packet) == size and packet.startswith(b'QLR1')
    result = subprocess.run([kernel, '--verify-request'], input=packet, capture_output=True, check=False)
    status, body = result.returncode, result.stdout
    assert status in (0, 1)
    if fault == 'digest':
        header, _, payload = body.split(b'\n', 2)
        body = b'\n'.join((header, b'0' * 64, payload))
    if fault == 'status':
        assert status == 0
        status = 1
    sys.stdout.buffer.write(struct.pack('<BI', status, len(body)) + body)
    sys.stdout.buffer.flush()
    header = sys.stdin.buffer.read(4)
sys.exit(2)
''')
                    shim.chmod(0o700)
                    output = folder/f'{fault}.qirf'
                    code, doc = self.run_cli('emit-ir', project, shim, f'--output={output}')
                    self.assertNotEqual(code, 0)
                    self.assertIsNone(doc['result'])
                    self.assertIn(message, doc['diagnostics'][0]['message'])
                    self.assertEqual(calls.read_text().splitlines(), ['--verify-request-stream'] * 2)
                    self.assertFalse(output.exists())

    def test_qrate_library_and_missing_kernel_never_fall_back(self):
        with tempfile.TemporaryDirectory(prefix='qleisli-qrate-gate-') as tmp:
            tmp = Path(tmp)
            (tmp/'src').mkdir()
            (tmp/'Qargo.toml').write_text('schema-version = 2\n[qrate]\nedition = "2026"\n[source]\nroot = "src"\n')
            project = current_source_project(FIXTURE/'library')
            (tmp/'src/library.qli').write_bytes((project/'library.qli').read_bytes())
            self.assertEqual(self.run_cli('check', tmp, KERNEL, '--qrate')[0], 0)
            code, document = self.run_cli('check', tmp, tmp/'missing', '--qrate')
            self.assertNotEqual(code, 0)
            self.assertIsNone(document['result'])


if __name__ == '__main__':
    unittest.main()
