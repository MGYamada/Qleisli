#!/usr/bin/env python3
"""Exercise QLV3 through the actual native executable, using retained small vectors.
Byte comparison is not a source-preservation or simulation-correctness proof.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
import argparse
from copy import deepcopy
import json
import os
from pathlib import Path
import struct
import subprocess
import tomllib

from native_packet import envelope, parse_reply, verification_projection, verification_request, MODES
from check_production_coverage import check_native_dispatch

ROOT = Path(__file__).resolve().parents[1]
FIXTURE = ROOT / 'tests/fixtures/verification_v030/execution-view-binding'
CONTRACT_VECTORS = ROOT / 'tests/fixtures/rinf_scalar/contract-walker-v2-vectors.json'
VERSION = tomllib.loads((ROOT / 'Cargo.toml').read_text())['package']['version']
EXACT_WORK_LIMIT = 20_000_000
LIMIT_REPLY = b'qleisli.native-result 3\nerror\nlimit\n'
WORK_REPLY = LIMIT_REPLY + b'exact_work\n'


def qdv(value):
    def node(v):
        if v is None:
            return b'\0'
        if type(v) is bool:
            return bytes([2 if v else 1])
        if type(v) is int:
            return b'\3' + struct.pack('<Q', v)
        if isinstance(v, str):
            data = v.encode()
            return b'\4' + struct.pack('<I', len(data)) + data
        if isinstance(v, list):
            return b'\5' + struct.pack('<I', len(v)) + b''.join(map(node, v))
        raise ValueError('unexpected shared-vector value')
    return b'QDV1' + node(value)


def inner(artifact, request=None):
    a = json.dumps(artifact, separators=(',', ':')).encode()
    r = b'' if request is None else json.dumps(request, separators=(',', ':')).encode()
    return b'QLV1' + struct.pack('<II', len(a), len(r)) + a + r


def check_response_contexts():
    """Synthetic framing negatives supplement, never replace, native decisions."""
    assert set(MODES) == check_native_dispatch(ROOT)
    for mode, (claim, scopes) in MODES.items():
        for scope in scopes:
            if mode == '--coefficient-check':
                payload = ('R_infty', 'membership')
                malformed = (('R_3',), ('R_infty',), ('R_infinity', 'membership'),
                             ('R_3', 'R_3-inclusion'), ('R_infty', 'unknown'))
            elif mode == '--hierarchy-coefficient-check':
                payload = ('R_infty', '0', '42')
                malformed = (('R_infty', '4', '42'), ('R_3', '0', '042'))
            elif mode in ('--hierarchy-equivalence-check', '--hierarchy-instrument-equivalence-check'):
                payload = ('R_infty', '42')
                malformed = (('R_infinity', '42'), ('R_infty', '042'))
            elif mode == '--hierarchy-openqasm-check':
                payload = ('R_infty', 'openqasm3-canonical-ordered-gate-r8-v1', '42', '1', '2', '1')
                malformed = (('R_infinity', *payload[1:]), (payload[0], 'other-profile', *payload[2:]),
                             (*payload[:2], '042', *payload[3:]), (*payload[:3], '0', *payload[4:]),
                             (*payload[:-1], '3'))
            else:
                payload = ('42',)
                malformed = (('042',), ('42 ',))
            header = f'qleisli.native-result 3\n{claim}\n2026\n{VERSION}\n{mode}\n{scope}\n'.encode()
            frame = header + ('\n'.join(payload) + '\n').encode()
            context = dict(edition='2026', product=VERSION, mode=mode, scope=scope)
            reply = parse_reply(frame, **context)
            assert reply.claim == claim and reply.payload == payload
            assert (reply.context.edition, reply.context.product, reply.context.mode,
                    reply.context.scope) == ('2026', VERSION, mode, scope)
            for changed in (
                    frame.replace(b'native-result 3', b'qirf-native 2'),
                    frame.replace(b'\n2026\n', b'\n2027\n'),
                    frame.replace(b'\n2026\n', b'\n02026\n'),
                    frame.replace(VERSION.encode(), b'0.0.0'),
                    frame.replace(mode.encode(), b'--unknown-native-mode'),
                    frame.replace(f'\n{scope}\n'.encode(), b'\nwrong-scope\n'),
                    frame.replace(f'\n{claim}\n'.encode(), b'\nunverified\n'),
                    *(header + ('\n'.join(bad) + '\n').encode() for bad in malformed),
                    frame[:-1], frame + b'\n', frame + b'extra\n'):
                try:
                    parse_reply(changed, **context)
                except ValueError:
                    pass
                else:
                    raise AssertionError(('ambiguous context accepted', changed))
        for code in ('format', 'limit', 'contract', 'invalid_ir', 'decoded_view', 'version', 'edition'):
            frame = f'qleisli.native-result 3\nerror\n{code}\n'.encode()
            context = dict(edition='2026', product=VERSION, mode=mode, scope=scopes[0])
            reply = parse_reply(frame, **context)
            assert reply.error == code and reply.context is None
            for changed in (frame[:-1], frame + b'0\n', frame.replace(code.encode(), b'unknown')):
                try:
                    parse_reply(changed, **context)
                except ValueError:
                    pass
                else:
                    raise AssertionError(('ambiguous failure accepted', changed))
    for edition in (None, 2026, 'latest', 'current', '*', '2027'):
        try:
            envelope(edition, b'original')
        except ValueError:
            pass
        else:
            raise AssertionError(('implicit or unsupported edition', edition))
    framed = envelope('2026', b'original', b'graph', b'caller', (7,))
    assert framed[:28] == b'QLV3' + struct.pack('<6I', 2026, 2, 8, 5, 6, 1)
    assert framed[28:] == b'originalgraphcaller' + struct.pack('<I', 7)


class Probe:
    def __init__(self, kernel, *, edition, legacy_kernel=None):
        self.kernel = kernel
        self.edition = edition
        self.legacy_kernel = legacy_kernel
        self.count = 0

    def check(self, mode, data, scope=None, error=None):
        result, projected = self.request(mode, data)
        if self.legacy_kernel is not None:
            legacy = subprocess.run([str(self.legacy_kernel), mode, VERSION], input=data,
                                    capture_output=True, timeout=60)
            assert (result.returncode, projected) == (legacy.returncode, legacy.stdout), (mode, result, legacy)
        self.count += 1
        reply = parse_reply(projected, edition=self.edition, product=VERSION,
                            mode=mode, scope=scope or 'inspection')
        if error:
            expected = error if isinstance(error, tuple) else (error,)
            assert result.returncode == 1 and reply.error in expected, (mode, result)
        else:
            assert result.returncode == 0 and reply.claim in ('accepted', 'pending'), (mode, result)
            assert reply.context.scope == scope, (scope, result)
            if reply.claim == 'accepted':
                assert len(reply.payload) == 2 and 0 <= int(reply.payload[0]) <= EXACT_WORK_LIMIT, reply
                requested = mode.partition('+')[0] in ('--qirf-contract', '--carrier-pure-check',
                                                       '--ordinary-root-check', '--qmatch-source-check')
                assert reply.payload[1] == ('1' if requested else '0'), reply
            else:
                check_pending_payload(mode, reply.payload)
        return reply

    def request(self, mode, data, *, budget=EXACT_WORK_LIMIT):
        packet = verification_request(VERSION, mode, data, budget=budget)
        result = subprocess.run([str(self.kernel), '--verify-request'], input=packet,
                                capture_output=True, timeout=60)
        return result, verification_projection(result.stdout, packet)

    def budget(self, mode, data, scope):
        accepted, frame = self.request(mode, data)
        assert accepted.returncode == 0
        reply = parse_reply(frame, edition=self.edition, product=VERSION, mode=mode, scope=scope)
        used = int(reply.payload[0])
        assert 0 < used <= EXACT_WORK_LIMIT
        # The ordinary no-request graph reports arithmetic exhaustion. A
        # budget above the protocol maximum fails before arithmetic starts.
        exhausted = LIMIT_REPLY
        if mode == '--qirf-native':
            assert scope in ('inspection', 'execution') and data[28:32] == b'QLV1'
            assert struct.unpack_from('<I', data, 36)[0] == 0
            exhausted = WORK_REPLY
        # request() already checked the v4 digest for this particular budget.
        for budget, status, expected in ((used, 0, frame), (used - 1, 1, exhausted),
                                         (EXACT_WORK_LIMIT + 1, 1, LIMIT_REPLY)):
            result, actual = self.request(mode, data, budget=budget)
            assert (result.returncode, actual) == (status, expected), (mode, budget, result)


def check_pending_payload(mode, payload):
    assert len(payload) >= 3 and 0 <= int(payload[0]) <= 2_000_000, payload
    assert 0 <= int(payload[1]) <= EXACT_WORK_LIMIT, payload
    bounds = [100_000]
    if mode != '--hierarchy-pending':
        bounds.append(8 if mode == '--hierarchy-fourier-pending' else 100_000)
    if mode == '--qpe-instrument-pending':
        bounds.append(16)
    position = 2
    for bound in bounds:
        assert position < len(payload), payload
        count = int(payload[position]); position += 1
        assert count <= bound and position + count <= len(payload), payload
        assert all(0 <= int(value) <= 99_999 for value in payload[position:position + count]), payload
        position += count
    assert position == len(payload), payload


def finite(probe):
    rows = json.loads((FIXTURE / 'finite-graph-vectors.json').read_text())
    for row in rows:
        original = inner(row['artifact'])
        view = qdv(row['view'])
        probe.check('--qirf-native', envelope('2026', original), 'inspection')
        probe.check('--qirf-native', envelope('2026', original, view), 'execution')
        wrong = qdv(['wrong-graph', *row['view'][1:]])
        probe.check('--qirf-native', envelope('2026', original, wrong), error='decoded_view')
        probe.check('--qirf-native', original, error='format')
    original = inner(rows[0]['artifact'])
    good = envelope('2026', original, qdv(rows[0]['view']))
    probe.budget('--qirf-native', envelope('2026', original), 'inspection')
    probe.budget('--qirf-native', good, 'execution')
    for bad in [good + b'x', good[:-1], b'QLV1' + good[4:], b'QLV2' + good[4:],
                good[:8] + struct.pack('<I', 99) + good[12:],
                good[:8] + struct.pack('<I', 0) + good[12:],
                good[:24] + struct.pack('<I', 100001) + good[28:]]:
        probe.check('--qirf-native', bad, error='format')
    for edition in (0, 2027, 2**32 - 1):
        probe.check('--qirf-native', good[:4] + struct.pack('<I', edition) + good[8:], error='edition')


def frame_errors(kernel):
    # VerificationRequest v1 gives framing errors priority over edition errors.
    # Probe.request checks both the version-4 header and the original digest.
    probe = Probe(kernel, edition='2026')
    for edition in (2026, 2027):
        def frame(scope=0, size=2, graph=b'', aliases=()):
            header = struct.pack('<6I', edition, scope, size, len(graph), 0, len(aliases))
            return b'QLV3' + header + b'{}' + graph + b''.join(struct.pack('<I', i) for i in aliases)

        for packet in (frame() + b'x', frame(size=3), frame(scope=3), frame(graph=b'x'),
                       frame(aliases=(0,)), frame(scope=1), frame(scope=2, graph=b'x')):
            probe.check('--qirf-native', packet, error='format')
        if edition == 2027:
            probe.check('--qirf-native', frame(), error='edition')
    return probe.count


def typed_source_indices(kernel):
    # With no receipts, both signatures reach the intentionally mismatched
    # final view. A bad source index must fail earlier without a runtime panic.
    unit = dict(tag='unit')
    program = dict(quantum_inputs=[], classical_inputs=[], operations=[],
                   quantum_outputs=[], classical_outputs=[], declared_effect='unitary')
    count = 0
    for kind in ('ordinary', 'runtime'):
        mode = f'--{kind}-root-check'
        request = dict(format=f'qleisli.{kind}-root-request', version=2,
                       profile=f'finite-{kind}-root-v2', selection='exported',
                       module='main', declaration='f', parameters=[], input_storage=[],
                       input_rows=[[]], public_effect='unitary')
        if kind == 'ordinary':
            request.update(basis=[unit], storage=unit)
        else:
            request.update(static_bases=[], static_naturals=[],
                           result=[dict(tag='finite', atom=unit)],
                           storage=[dict(tag='ordinary', basis=[unit], storage=unit)])
        for index in (None, 1, 7, 0xffffffff):
            evidence = [] if index is None else [
                dict(signature=unit, implementation=0, specification=0,
                     identity=dict(implementation='main::f', specification='main::f',
                                   sources=[index]))]
            artifact = dict(format='qleisli.finite-ir', version=1, profile='finite-v0',
                            root=0, root_interface=None, programs=[program], evidence=evidence,
                            sources=[dict(path='main', text='pub unitary fn f()->Unit{()}')])
            data = envelope('2026', inner(artifact, request), qdv([]))
            packet = verification_request(VERSION, mode, data)
            result = subprocess.run([kernel, '--verify-request'], input=packet,
                                    env=dict(os.environ, LEAN_ABORT_ON_PANIC='1'),
                                    capture_output=True, timeout=60)
            assert result.returncode == 1 and not result.stderr, (mode, index, result)
            projected = verification_projection(result.stdout, packet)
            expected = b'decoded_view' if index is None else b'invalid_ir'
            assert projected.splitlines()[1:3] == [b'error', expected], (mode, index, projected)
            count += 1
    return count


def finite_selection(kernel):
    row = json.loads((FIXTURE / 'finite-graph-vectors.json').read_text())[0]
    body = envelope('2026', inner(row['artifact']), qdv(row['view']))
    probe = Probe(kernel, edition='2026')
    for selector in ('--qirf-native+R_3', '--qirf-native+R_infty', '--qirf-native+R_3-inclusion'):
        reply = probe.check(selector, body, 'execution')
        assert reply.context.mode == selector
    for selector in ('--qirf-r3-check+R_infty', '--hierarchy-pending+R_infty',
                     '--qirf-native+R_infinity', '--qirf-native+R_3+R_infty'):
        result, frame = probe.request(selector, body)
        assert (result.returncode, frame) == (1, b'qleisli.native-result 3\nerror\nformat\n')
    inclusion = '--qirf-native+R_3-inclusion'
    original = inner(row['artifact'])
    probe.check(inclusion, envelope('2026', original), error='format')
    for caller in json.loads((FIXTURE / 'caller-alias-recipes.json').read_text()):
        original, graph = inner(caller['artifact']), qdv(caller['graph_view'])
        caller_packet = envelope('2026', original, graph, qdv(caller['view']), caller['indices'])
        probe.check('--qirf-native+R_3', caller_packet, 'caller')
        assert probe.check(inclusion, caller_packet, 'caller').context.mode == inclusion
        wrong = qdv(['wrong-caller', *caller['view'][1:]])
        probe.check(inclusion, envelope('2026', original, graph, wrong, caller['indices']),
                    error='decoded_view')
        if len(caller['artifact']['evidence']) > 1:
            changed = [1 - caller['indices'][0], *caller['indices'][1:]]
            probe.check(inclusion, envelope('2026', original, graph, qdv(caller['view']), changed),
                        error='decoded_view')
        absent = [len(caller['artifact']['evidence']), *caller['indices'][1:]]
        probe.check(inclusion, envelope('2026', original, graph, qdv(caller['view']), absent),
                    error='invalid_ir')
    return probe.count + 4


def contract_allowance(probe, source, view):
    # Deliberately retain the small matrix. A contract refusal shows the
    # checker got past the allowance check without building a dense 8-bit case.
    mode = '--qirf-contract'
    bits = dict(tag='bits', width=8)
    request = source['request'] | dict(domain=bits, codomain=bits)
    original = inner(source['artifact'], request)
    wide = envelope('2026', original, qdv(view))
    inspection = envelope('2026', original)
    narrow = envelope('2026', inner(source['artifact'], source['request']), qdv(view))
    other = envelope('2026', inner(source['artifact'], request | dict(kind='leaf')), qdv(view))
    for packet, budget, error in (
            (wide, 20_000_001, 'contract'), (wide, 40_000_000, 'contract'),
            (wide, 40_000_001, 'limit'), (inspection, 20_000_001, 'limit'),
            (narrow, 20_000_001, 'limit'), (other, 20_000_001, 'limit')):
        result, frame = probe.request(mode, packet, budget=budget)
        assert (result.returncode, frame) == (1, f'qleisli.native-result 3\nerror\n{error}\n'.encode()), result
        probe.count += 1


def contracts(probe):
    selected = Probe(probe.kernel, edition=probe.edition)
    inclusion = '--qirf-contract+R_3-inclusion'
    sources = json.loads(CONTRACT_VECTORS.read_text())
    for row in json.loads((FIXTURE / 'complete-contract-vectors.json').read_text()):
        source = sources[row['source_index']]
        request = source['request'] | ({'expected_artifact': row['expected_artifact']}
                                      if 'expected_artifact' in row else {})
        original = inner(source['artifact'], request)
        view = ['native-contract', source['view'], row['actual_graph'], row['expected_graph']]
        probe.check('--qirf-contract', envelope('2026', original), 'inspection')
        execution = envelope('2026', original, qdv(view))
        probe.check('--qirf-contract', execution, 'execution')
        if request['kind'] == 'pure-leaf':
            probe.budget('--qirf-contract', execution, 'execution')
            contract_allowance(selected, source, view)
        selected.check(inclusion, envelope('2026', original), error='format')
        selected.check(inclusion, envelope('2026', original, qdv(view)), 'execution')
        wrong_request = ['wrong-request', *source['view'][1:]]
        selected.check(inclusion, envelope('2026', original, qdv([view[0], wrong_request, *view[2:]])),
                       error='decoded_view')
        probe.check('--qirf-contract', envelope('2026', original, qdv(['wrong-contract', *view[1:]])),
                    error='decoded_view')
        probe.check('--qirf-contract', original, error='format')
        actual = row['actual_graph']
        caller = ['caller-origin', actual[2], actual[6], []]
        probe.check('--qirf-contract', envelope('2026', original, qdv(view), qdv(caller)), 'caller')
        selected.check(inclusion, envelope('2026', original, qdv(view), qdv(caller)), 'caller')
        probe.check('--qirf-contract', envelope('2026', original, qdv(view), qdv(['wrong-caller', *caller[1:]])),
                    error='decoded_view')
    return selected.count


def callers(probe):
    for row in json.loads((FIXTURE / 'caller-alias-recipes.json').read_text()):
        original, graph = inner(row['artifact']), qdv(row['graph_view'])
        probe.check('--qirf-native', envelope('2026', original, graph, qdv(row['view']), row['indices']), 'caller')
        wrong = qdv(['wrong-caller', *row['view'][1:]])
        probe.check('--qirf-native', envelope('2026', original, graph, wrong, row['indices']), error='decoded_view')


def qmatch_work_boundary(probe, original, base_work):
    # Trailing whitespace changes source-byte work while preserving every
    # original span and operation. Update both copies of the source identity.
    def check(padding, error=None):
        row = deepcopy(original)
        source = row['artifact']['sources'][0]
        graph = row['view'][1]
        for record in [graph[3][0], graph[5][0][4][3][0]]:
            assert record == ['source', source['path'], source['text']]
            record[2] += ' ' * padding
        source['text'] += ' ' * padding
        data = envelope('2026', inner(row['artifact'], row['request']), qdv(row['view']))
        return probe.check('--qmatch-source-check', data, 'execution', error=error)

    # Measure this executable's cost per byte on the same tiny circuit.
    # The public allowance is fixed even as the source-reading algorithm improves.
    extra_work = int(check(64).payload[0]) - base_work
    per_byte, remainder = divmod(extra_work, 64)
    assert per_byte > 0 and remainder == 0
    inside = (EXACT_WORK_LIMIT - base_work) // per_byte
    assert 64 < inside < 65_536
    used = int(check(inside).payload[0])
    assert used == base_work + inside * per_byte
    assert used <= EXACT_WORK_LIMIT < used + per_byte
    check(inside + 1, 'limit')


def qmatch(probe):
    directory = ROOT / 'tests/fixtures/qmatch_v030'
    rows = []
    for path, count in [(directory / 'execution-cases.json', 26),
                        (directory / 'nominal-execution-cases.json', 26),
                        (directory / 'body-execution-cases.json', 14),
                        (ROOT / 'tests/fixtures/qmatch_v030/lexical-shadow-execution-cases.json', 4)]:
        cases = json.loads(path.read_text())['cases']
        assert len(cases) == count
        rows.extend(cases)
    for row in rows:
        # Run the saved source and literal QDV in the same isolated prelude
        # environment. Preserve all original offsets and malformed view fields.
        row['artifact']['sources'].append({'path': 'std::prelude', 'text': ''})
        view = row['view']
        if (isinstance(view, list) and len(view) > 1 and isinstance(view[1], list)
                and len(view[1]) > 3 and isinstance(view[1][3], list)):
            view[1][3].append(['source', 'std::prelude', ''])
        original = inner(row['artifact'], row['request'])
        graph = qdv(row['view'])
        error = (None if row['accepted'] else 'decoded_view'
                 if row['error'] == 'decodedView' else ('invalid_ir', 'contract', 'limit'))
        if not row['accepted'] and 'native_code' in row:
            assert row['native_code'] in ('equation', 'request', 'decodedView')
            error = 'decoded_view' if row['native_code'] == 'decodedView' else 'contract'
        reply = probe.check('--qmatch-source-check', envelope('2026', original, graph),
                            'execution', error=error)
        if row['name'] == 'original-exact-i':
            qmatch_work_boundary(probe, row, int(reply.payload[0]))
            probe.budget('--qmatch-source-check', envelope('2026', original, graph), 'execution')
        if row['accepted']:
            probe.check('--qmatch-source-check', envelope('2026', original), error='format')
            probe.check('--qmatch-source-check', envelope('2026', original, graph, qdv([])),
                        'caller', error='format')
            probe.check('--qmatch-source-check', original, error='format')
            probe.check('--qmatch-source-check', envelope('2026', original, b'QDV1'),
                        'execution', error='format')


def hierarchy(kernel, directory):
    probe = Probe(kernel, edition='2026')
    modes = ['--hierarchy-pending', '--hierarchy-request-pending', '--hierarchy-fourier-pending',
             '--instrument-pending', '--qpe-instrument-pending']
    for index, mode in enumerate(modes):
        original = (directory / f'{index}.bridge').read_bytes()
        graph = (directory / f'{index}.qdv').read_bytes()
        probe.check(mode, envelope('2026', original), 'inspection')
        probe.check(mode, envelope('2026', original, graph), 'execution')
        # Valid QDV1 framing with a different top-level record name.
        wrong = bytearray(graph)
        assert wrong[4] == 5 and wrong[9] == 4
        wrong[14] ^= 1
        probe.check(mode, envelope('2026', original, bytes(wrong)), error='decoded_view')
        probe.check(mode, original, error='format')
        probe.check(mode, envelope('2026', original, graph, qdv(['caller-origin']), []), error='format')
    return probe.count


def scalar_coefficients(kernel):
    mode = '--coefficient-check'
    probe = Probe(kernel, edition='2026')
    one = b'rinfty-sparse-v1\n1\n0 0 1 0\n'
    sixteenth = b'rinfty-sparse-v1\n1\n1 4 1 0\n'
    cases = (
        (b'\0' + one, 0, 'coefficient-checked', ('R_3', 'membership')),
        (b'\1' + sixteenth, 0, 'coefficient-checked', ('R_infty', 'membership')),
        (b'\2' + struct.pack('<I', len(one)) + one + one,
         0, 'coefficient-checked', ('R_infty', 'R_3-inclusion')),
        (b'\0' + sixteenth, 1, 'error', ('coefficient_domain',)),
    )
    for original, expected_exit, claim, payload in cases:
        result, frame = probe.request(mode, envelope('2026', original))
        reply = parse_reply(frame, edition='2026', product=VERSION, mode=mode, scope='inspection')
        assert (result.returncode, reply.claim, reply.payload) == (expected_exit, claim, payload), reply
    return len(cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--kernel', type=Path, default=os.environ.get('QLEISLI_KERNEL',
                        ROOT / 'lean-kernel/.lake/build/bin/qleisli-kernel'))
    parser.add_argument('--legacy-kernel', type=Path, help='separate offline differential replay executable')
    args = parser.parse_args()
    check_response_contexts()
    kernel = args.kernel.resolve()
    probe = Probe(kernel, edition='2026', legacy_kernel=args.legacy_kernel)
    finite(probe)
    selected_count = contracts(probe)
    callers(probe)
    qmatch(probe)
    count = probe.count + selected_count + finite_selection(kernel) + scalar_coefficients(kernel) + frame_errors(kernel)
    count += typed_source_indices(kernel)
    print(f'VerificationRequest v1 finite/contract/caller/qmatch/coefficient checks: {count} passed')


if __name__ == '__main__':
    main()
