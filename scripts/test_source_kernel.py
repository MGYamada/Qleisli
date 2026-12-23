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
import shutil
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

    def test_native_body_rejection_blocks_every_action_that_selects_it(self):
        # Interpose a rejection for the one-bit body with two T calls. A plain
        # check covers it even when unused. The other actions cover it once
        # main reaches it.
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
                unused, reached = current_source_fixture(FIXTURE/source), tmp/source
                shutil.copytree(unused, reached)
                main = (reached/'main.qli').read_text()
                self.assertEqual(main.count('measure_z(init0())'), 1)
                (reached/'main.qli').write_text(
                    main.replace('measure_z(init0())', 'measure_z(unused_phase(init0()))'))
                for number, (action, flags) in enumerate([
                    ('check', []), ('check', ['--entry-only']), ('run', []),
                    ('sample', ['--shots=2', '--seed=5']), ('emit-ir', []),
                ]):
                    for project, blocked in [(unused, number == 0), (reached, True)]:
                        with self.subTest(source=source, action=action, flags=flags, reached=project == reached):
                            def invoke(kernel, name):
                                output = tmp/f'{source}-{blocked}-{name}.qirf'
                                extra = [f'--output={output}'] if action == 'emit-ir' else []
                                return *self.run_cli(action, project, kernel, *flags, *extra), output
                            self.assertEqual(invoke(None, 'ordinary')[0], 0)
                            code, document, output = invoke(shim, 'selected')
                            self.assertEqual(output.exists(), action == 'emit-ir' and not blocked)
                            if not blocked:
                                self.assertEqual(code, 0)
                                continue
                            self.assertNotEqual(code, 0)
                            self.assertIsNone(document['result'])
                            diagnostic = document['diagnostics'][0]
                            self.assertEqual(diagnostic['code'], 'invalid_ir')
                            self.assertIn('contract:', diagnostic['message'])
                            self.assertIn('unused_phase', diagnostic['message'])

    @unittest.skipUnless(os.name == 'posix', 'Unix stream, signal and working directory')
    def test_checker_panic_aborts_with_a_fixed_child_environment(self):
        project = ROOT/'examples/bell'
        with tempfile.TemporaryDirectory(prefix='qleisli-panic-') as tmp:
            artifact = Path(tmp)/'bell.qirf'
            code, _ = self.run_cli('emit-ir', project, KERNEL, f'--output={artifact}')
            self.assertEqual(code, 0)
            shim, log = Path(tmp)/'panic', Path(tmp)/'log'
            shim.write_text(f'#!{sys.executable}\n'
                            f'kernel, log = {str(KERNEL)!r}, {str(log)!r}\n' + r'''
import os, resource, struct, subprocess, sys
resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
abort = os.environ.get('LEAN_ABORT_ON_PANIC') == '1'
with open(log, 'a') as f:
    print(sys.argv[1], os.getcwd(), abort, 'QLEISLI_TEST_PARENT' in os.environ, file=f)
if sys.argv[1:] == ['--verify-request-stream']:
    header = sys.stdin.buffer.read(4)
    if not header:
        sys.exit(0)
    request = sys.stdin.buffer.read(struct.unpack('<I', header)[0])
else:
    assert sys.argv[1:] == ['--verify-request']
    request = sys.stdin.buffer.read()
result = subprocess.run([kernel, '--verify-request'], input=request, capture_output=True, check=True)
if sys.argv[1:] == ['--verify-request']:
    # A panic after a complete acceptance must still prevent admission.
    sys.stdout.buffer.write(result.stdout)
    sys.stdout.buffer.flush()
if abort:
    with open(log, 'a') as f:
        print('abort', file=f)
    os.abort()
''')
            shim.chmod(0o700)
            for command, source, flags, calls in [
                ('check', project, [], ['--verify-request-stream'] * 2),
                ('verify-ir', artifact, ['--edition=2026'], ['--verify-request']),
            ]:
                with self.subTest(command=command):
                    log.write_text('')
                    result = subprocess.run(
                        [BINARY, command, source, '--lean-kernel=./panic', '--format=json', *flags],
                        cwd=tmp, env=dict(os.environ, LEAN_ABORT_ON_PANIC='0', QLEISLI_TEST_PARENT='1'),
                        capture_output=True, timeout=90)
                    self.assertEqual(result.returncode, 1, result)
                    self.assertEqual(log.read_text().splitlines(),
                                     [f'{flag} / True False' for flag in calls] + ['abort'])
                    doc = json.loads(result.stdout)
                    self.assertIsNone(doc['result'])
                    self.assertEqual(doc['diagnostics'][0]['code'], 'project')

    @unittest.skipUnless(os.name == 'posix', 'executable checker shim')
    def test_transport_errors_and_bound_refusals_have_distinct_codes(self):
        project = ROOT/'examples/bell'
        with tempfile.TemporaryDirectory(prefix='qleisli-reply-') as tmp:
            artifact = Path(tmp)/'bell.qirf'
            code, _ = self.run_cli('emit-ir', project, KERNEL, f'--output={artifact}')
            self.assertEqual(code, 0)
            self.assertEqual(self.run_cli('verify-ir', artifact, KERNEL)[0], 0)
            for fault, message in [
                ('empty', 'protocol or request identity'),
                ('header', 'protocol or request identity'),
                ('digest', 'protocol or request identity'),
                ('truncate', 'truncated or trailing'),
                ('edition', 'context disagrees'),
                ('scope', 'context disagrees'),
                ('work', 'work bound'),
                ('work-syntax', 'noncanonical native work'),
                ('request', 'request coverage'),
                ('status', 'returned acceptance'),
                ('format', 'rejected the artifact'),
                ('contract', 'rejected the artifact'),
                ('limit', 'native checker limit in'),
            ]:
                shim = Path(tmp)/fault
                shim.write_text(f'#!{sys.executable}\n'
                                f'kernel, fault = {str(KERNEL)!r}, {fault!r}\n' + r'''
import subprocess, sys
request = sys.stdin.buffer.read()
if sys.argv[1:] == ['--verify-request-stream']:
    assert not request
    print('{"format":"qleisli.kernel-result","version":1,"profile":"phase256-word-v1",'
          '"accepted":false,"code":"usage","stage":"usage"}')
    sys.exit(2)
assert sys.argv[1:] == ['--verify-request']
result = subprocess.run([kernel, '--verify-request'], input=request, capture_output=True, check=True)
lines = result.stdout.split(b'\n')
assert lines[2] == b'accepted' and lines[-1] == b''
if fault in ('format', 'contract', 'limit'):
    sys.stdout.buffer.write(b'\n'.join(lines[:2] + [b'error', fault.encode(), b'']))
    sys.exit(1)
if fault == 'empty':
    sys.exit(0)
if fault == 'header':
    lines[0] = b'qleisli.native-result 3'
elif fault == 'digest':
    lines[1] = b'0' * 64
elif fault == 'truncate':
    lines.pop()
elif fault == 'edition':
    lines[3] = b'2027'
elif fault == 'scope' and lines[6] == b'execution':
    # Leave caller-scope replies intact to reach nested evidence in the project.
    lines[6] = b'inspection'
elif fault == 'work':
    lines[7] = b'99999999'
elif fault == 'work-syntax':
    lines[7] = b'00'
elif fault == 'request':
    lines[8] = b'1' if lines[8] == b'0' else b'0'
sys.stdout.buffer.write(b'\n'.join(lines))
sys.exit(1 if fault == 'status' else 0)
''')
                shim.chmod(0o700)
                for action, source in [('check', project), ('verify-ir', artifact)]:
                    with self.subTest(fault=fault, action=action):
                        code, doc = self.run_cli(action, source, shim)
                        self.assertEqual(code, 1)
                        self.assertIsNone(doc['result'])
                        diagnostic, = doc['diagnostics']
                        expected = 'project'
                        if fault in ('format', 'contract', 'limit'):
                            expected = 'invalid_ir' if action == 'check' and fault != 'limit' else fault
                        self.assertEqual(diagnostic['code'], expected, diagnostic)
                        self.assertIn(message, diagnostic['message'])

    @unittest.skipUnless(os.name == 'posix', 'project request streams use Unix nonblocking pipes')
    def test_project_stream_rolls_over_after_256_requests(self):
        with tempfile.TemporaryDirectory(prefix='qleisli-stream-rollover-') as tmp:
            project = Path(tmp) / 'project'
            project.mkdir()
            (project / 'Qargo.toml').write_text('schema-version = 2\n\n[qrate]\nedition = "2026"\n')
            declarations = [
                f"pub unitary fn retained{i}(q: Q<Bit>) -> Q<Bit> {{ q }}" for i in range(260)
            ]
            # Emission selects only what main reaches, so call every declaration.
            calls = ' '.join(f'let q = retained{i}(q);' for i in range(260))
            (project / 'main.qli').write_text('\n'.join([
                'use std::state::init0;', *declarations,
                f'observe fn main() -> Bit {{ let q = init0(); {calls} measure_z(q) }}', '']))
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
                ('replay', 'request identity differs'),
                ('frame', 'invalid Lean native reply frame'),
                ('truncate', 'truncated Lean native reply frame'),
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
first = None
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
    if fault == 'replay':
        if first is None:
            first = body
        else:
            assert first != body
            body = first
    if fault == 'frame':
        status = 2
    if fault == 'truncate':
        sys.stdout.buffer.write(struct.pack('<BI', status, len(body)) + body[:-1])
        sys.exit(0)
    sys.stdout.buffer.write(struct.pack('<BI', status, len(body)) + body)
    sys.stdout.buffer.flush()
    header = sys.stdin.buffer.read(4)
sys.exit(2)
''')
                    shim.chmod(0o700)
                    output = folder/f'{fault}.qirf'
                    source = ROOT/'examples/bell' if fault == 'replay' else project
                    code, doc = self.run_cli('emit-ir', source, shim, f'--output={output}')
                    self.assertNotEqual(code, 0)
                    self.assertIsNone(doc['result'])
                    self.assertEqual(doc['diagnostics'][0]['code'], 'project')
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
