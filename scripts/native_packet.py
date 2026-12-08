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


def verification_projection(output, request):
    identity = hashlib.sha256(request).hexdigest().encode('ascii')
    prefix = b'qleisli.native-result 4\n' + identity + b'\n'
    if not output.startswith(prefix):
        raise ValueError('native response protocol or request identity differs')
    return b'qleisli.native-result 3\n' + output[len(prefix):]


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
