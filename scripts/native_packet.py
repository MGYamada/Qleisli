"""QLV3 framing for explicitly selected native test/packaging contexts.
This adapter supplies data only, never acceptance or an execution handle.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0.
"""
from dataclasses import dataclass
import hashlib
import struct
import subprocess


def verification_request(product, mode, body, *, budget=20_000_000):
    version, selector = product.encode('ascii'), mode.encode('ascii')
    if not 0 < len(version) <= 64 or not 0 < len(selector) <= 64 or len(body) > 64 << 20:
        raise ValueError('verification request limit')
    return b'QLR1' + struct.pack('<3I', budget, len(version), len(selector)) + version + selector + body


@dataclass(frozen=True)
class VerificationWork:
    kind: str
    used: int
    limit: int
    requested: int | None = None


def _work_number(value):
    if not value.isdigit() or len(value) > 256 or len(value) > 1 and value.startswith(b'0'):
        raise ValueError('noncanonical native work amount')
    return int(value)


def verification_response(output, request):
    """Check the v4 binding and retain work details beside the v3 projection.

    Replay also reads earlier v4 kernels. Only those replies which carry
    work fields need the additional framing checks here.
    """
    identity = hashlib.sha256(request).hexdigest().encode('ascii')
    prefix = b'qleisli.native-result 4\n' + identity + b'\n'
    if not output.startswith(prefix):
        raise ValueError('native response protocol or request identity differs')
    body = output[len(prefix):]
    header = b'qleisli.native-result 3\n'
    fields = body.split(b'\n')
    if b'source_work' not in fields and b'exact_work' not in fields:
        return header + body, None
    if len(request) < 16 or request[:4] != b'QLR1':
        raise ValueError('missing work request header')
    budget, version_size, mode_size = struct.unpack_from('<3I', request, 4)
    start = 16 + version_size
    if not (0 < version_size <= 64 and 0 < mode_size <= 64 and start + mode_size < len(request)):
        raise ValueError('invalid work request selector')
    mode = request[start:start + mode_size]
    packet = request[start + mode_size:]
    base = mode.partition(b'+')[0]
    if budget > 40_000_000 or budget > 20_000_000 and not (
            base == b'--qirf-contract' and len(packet) >= 28 and struct.unpack_from('<I', packet, 8)[0] == 1):
        raise ValueError('invalid native allowance')
    if fields[:2] == [b'error', b'limit']:
        if fields[2:] == [b'exact_work', b'']:
            return header + body, None
        if len(fields) != 6 or fields[-1] or fields[2] not in (b'exact_work', b'source_work'):
            raise ValueError('invalid native work refusal')
        used, requested = map(_work_number, fields[3:5])
        limit = budget if fields[2] == b'exact_work' else 20_000_000
        if used > limit or not requested or (limit <= 20_000_000 and used + requested <= limit):
            raise ValueError('inconsistent native work refusal')
        detail = fields[2] == b'exact_work' and (
            base == b'--qmatch-source-v5-check' or
            base == b'--qirf-native' and len(packet) >= 40 and
            struct.unpack_from('<I', packet, 8)[0] <= 1 and packet[36:40] == bytes(4))
        projected = header + b'error\nlimit\n' + (b'exact_work\n' if detail else b'')
        return projected, VerificationWork(fields[2].decode(), used, limit, requested)
    if (len(fields) != 11 or fields[-1] or fields[0] != b'accepted' or fields[3] != mode
            or fields[1] != b'2026' or fields[2] != request[16:start]
            or len(packet) < 28 or packet[:4] != b'QLV3'
            or fields[7] != b'source_work' or fields[6] not in (b'0', b'1')
            or _work_number(fields[5]) > budget):
        raise ValueError('invalid native source work trailer')
    edition, scope = struct.unpack_from('<2I', packet, 4)
    if edition != 2026 or scope > 2 or fields[4] != (b'inspection', b'execution', b'caller')[scope]:
        raise ValueError('native work context disagrees with the request')
    ordinary = base in (b'--qirf-native', b'--qirf-r3-check', b'--qirf-r-infty-check')
    typed = base in (b'--carrier-pure-check', b'--ordinary-root-check', b'--runtime-root-check',
                     b'--qmatch-source-check', b'--qmatch-source-v5-check')
    if not (ordinary and fields[4] in (b'execution', b'caller')
            or typed and fields[4] == b'execution' or base == b'--qirf-contract'):
        raise ValueError('unexpected native source work scope')
    used, limit = map(_work_number, fields[8:10])
    if limit != 20_000_000 or used > limit:
        raise ValueError('invalid native source work allowance')
    return header + b'\n'.join(fields[:7]) + b'\n', VerificationWork('source_work', used, limit)


def verification_projection(output, request):
    return verification_response(output, request)[0]


def run_verification(arguments, *, input, **options):
    """Invoke the stable dispatcher and project its identity-bound profile reply."""
    kernel, mode, product = arguments
    packet = verification_request(product, mode, input)
    result = subprocess.run([kernel, '--verify-request'], input=packet, **options)
    result.stdout = verification_projection(result.stdout, packet)
    return result


def envelope(edition, original, graph=b'', caller=b'', indices=()):
    if edition != '2026':
        raise ValueError('select the supported constitutional edition explicitly: 2026')
    scope = 2 if caller else 1 if graph else 0
    if not original or (caller and not graph) or (indices and not caller):
        raise ValueError('incomplete native envelope')
    if len(indices) > 100000 or len(graph) + len(caller) > 64 << 20:
        raise ValueError('native view limits')
    size = 28 + len(original) + len(graph) + len(caller) + 4 * len(indices)
    if size > 64 << 20:
        raise ValueError('native envelope limit')
    return (b'QLV3' + struct.pack('<6I', 2026, scope, len(original), len(graph), len(caller), len(indices))
            + original + graph + caller + b''.join(struct.pack('<I', i) for i in indices))


MODES = {
    '--qirf-native': ('accepted', ('inspection', 'execution', 'caller')),
    '--qirf-r3-check': ('accepted', ('inspection', 'execution', 'caller')),
    '--qirf-r-infty-check': ('accepted', ('inspection', 'execution', 'caller')),
    '--coefficient-check': ('coefficient-checked', ('inspection',)),
    '--hierarchy-coefficient-check': ('pending', ('execution',)),
    '--hierarchy-equivalence-check': ('equivalent', ('execution',)),
    '--hierarchy-instrument-equivalence-check': ('equivalent', ('execution',)),
    '--hierarchy-openqasm-check': ('realization-checked', ('execution',)),
    '--qirf-contract': ('accepted', ('inspection', 'execution', 'caller')),
    '--carrier-pure-check': ('accepted', ('execution',)),
    '--ordinary-root-check': ('accepted', ('execution',)),
    '--runtime-root-check': ('accepted', ('execution',)),
    '--qmatch-source-check': ('accepted', ('execution',)),
    '--qmatch-source-v5-check': ('accepted', ('execution',)),
    '--openqasm-placement-check': ('placement-checked', ('execution',)),
    '--hierarchy-pending': ('pending', ('inspection', 'execution')),
    '--hierarchy-request-pending': ('pending', ('inspection', 'execution')),
    '--hierarchy-control-pending': ('pending', ('execution',)),
    '--hierarchy-fourier-pending': ('pending', ('inspection', 'execution')),
    '--instrument-pending': ('pending', ('inspection', 'execution')),
    '--qpe-instrument-pending': ('pending', ('inspection', 'execution')),
    '--engineering-pure-check': ('engineering-checked', ('execution',)),
    '--engineering-pure-tensor-check': ('engineering-checked', ('execution',)),
    '--qirf-engineering-instrument-native': ('engineering-checked', ('execution',)),
    '--engineering-openqasm-check': ('engineering-checked', ('execution',)),
    '--engineering-openqasm-gate-check': ('engineering-checked', ('execution',)),
    '--readout-check': ('checked', ('inspection',)),
    '--preparation-check': ('checked', ('inspection',)),
}
FINITE_MODES = frozenset((
    '--qirf-native', '--qirf-contract', '--carrier-pure-check', '--ordinary-root-check',
    '--runtime-root-check', '--qmatch-source-check', '--qmatch-source-v5-check',
))
DOMAINS = frozenset(('R_3', 'R_infty'))
ERRORS = frozenset(('format', 'limit', 'contract', 'invalid_ir', 'decoded_view',
                    'version', 'edition', 'coefficient_domain'))


@dataclass(frozen=True)
class Context:
    edition: str
    product: str
    mode: str
    scope: str


@dataclass(frozen=True)
class Reply:
    claim: str
    context: Context | None
    payload: tuple[str, ...]

    @property
    def error(self):
        return self.payload[0] if self.claim == 'error' else None


def parse_reply(output, *, edition, product, mode, scope):
    """Match the actual current context; each consumer must check its full payload.

    Errors assert no successful context. Old replies are never translated.
    """
    base, separator, domain = mode.partition('+')
    if (edition != '2026' or not product or base not in MODES
            or scope not in ('inspection', 'execution', 'caller')
            or separator and (base not in FINITE_MODES or domain not in DOMAINS | {'R_3-inclusion'})):
        raise ValueError('invalid explicit native invocation context')
    fields = output.decode('ascii').split('\n')
    if fields[:1] != ['qleisli.native-result 3']:
        raise ValueError('unknown native response protocol')
    if len(fields) == 4 and fields[1] == 'error' and fields[2] in ERRORS and fields[3] == '':
        return Reply('error', None, (fields[2],))
    claim, scopes = MODES[base]
    if (len(fields) < 8 or fields[-1] != '' or scope not in scopes
            or domain == 'R_3-inclusion' and scope == 'inspection'
            or fields[1:6] != [claim, edition, product, mode, scope]):
        raise ValueError('native reply context disagrees with the invocation')
    payload = tuple(fields[6:-1])
    numbers = payload
    if base == '--coefficient-check':
        if payload not in (('R_3', 'membership'), ('R_infty', 'membership'),
                           ('R_infty', 'R_3-inclusion'), ('R_infty', 'phase-computation')):
            raise ValueError('invalid scalar coefficient payload')
        numbers = ()
    if base == '--hierarchy-coefficient-check':
        if len(payload) < 3 or payload[0] not in DOMAINS or payload[1] not in ('0', '1', '2', '3'):
            raise ValueError('invalid hierarchy coefficient payload')
        numbers = payload[3:] if payload[0] == 'R_infty' and payload[2] == 'R_3-inclusion' else payload[2:]
    if base in ('--hierarchy-equivalence-check', '--hierarchy-instrument-equivalence-check'):
        if len(payload) != 2 or payload[0] not in DOMAINS:
            raise ValueError('invalid hierarchy equivalence payload')
        numbers = payload[1:]
    if base == '--hierarchy-openqasm-check':
        if (len(payload) != 6 or payload[0] not in DOMAINS
                or payload[1] != 'openqasm3-canonical-ordered-gate-r8-v1'
                or payload[3] not in ('1', '2')):
            raise ValueError('invalid exact OpenQASM realization payload')
        numbers = payload[2:]
    if any(not value.isascii() or not value.isdecimal() or len(value) > 10
           or len(value) > 1 and value.startswith('0') for value in numbers):
        raise ValueError('noncanonical native payload integer')
    if base == '--hierarchy-openqasm-check' and not 0 <= int(payload[5]) <= int(payload[4]) <= 8:
        raise ValueError('invalid literal gate counts')
    return Reply(claim, Context(edition, product, mode, scope), payload)
