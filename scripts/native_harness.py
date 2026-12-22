#!/usr/bin/env python3
"""Compile independent native test drivers against one current kernel library.

Only build products are shared within a CI invocation, never test results.
Standalone comparisons build their dependency before compiling their driver.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import hashlib
from dataclasses import dataclass
import json
import os
from pathlib import Path
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / 'lean-kernel'
LIBRARY = PACKAGE / '.lake/build/lib/libqleisli__kernel_QleisliKernel.a'
BUILD_ENV = 'QLEISLI_NATIVE_BUILD'
TRACE_ENV = 'QLEISLI_NATIVE_TRACE'


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_identity():
    # The source closure has always excluded .lake. Prune it before
    # enumerating files. validate() separately hashes every required product.
    def fail(error):
        raise error

    paths = []
    for base, directories, files in os.walk(PACKAGE, onerror=fail):
        directories[:] = [name for name in directories if name != '.lake']
        for name in files:
            path = Path(base) / name
            if (path.suffix == '.lean' or name in {'lakefile.toml', 'lake-manifest.json', 'lean-toolchain'}):
                if path.is_file() and '.lake' not in path.parts:
                    paths.append(path)
    return {str(path.relative_to(ROOT)): digest(path) for path in sorted(paths)}


def run(command, directory, log, timeout=600):
    started = time.monotonic()
    result = subprocess.run(command, cwd=directory, capture_output=True, text=True, timeout=timeout)
    log.append(dict(command=[str(x) for x in command], cwd=str(directory), exit=result.returncode,
                    stdout=result.stdout, stderr=result.stderr, seconds=time.monotonic() - started))
    if result.returncode:
        raise RuntimeError(json.dumps(log[-1]))
    return result.stdout


def prepare(path, log):
    """Called once by the runner, after its fresh native build/audit gates."""
    if path.exists():
        raise ValueError('refuse an existing native build binding')
    before = source_identity()
    run(['lake', 'build', 'QleisliKernel:static'], PACKAGE, log)
    if before != source_identity():
        raise ValueError('kernel sources changed during native library build')
    products = {str(p.relative_to(ROOT)): digest(p) for p in sorted((PACKAGE / '.lake/build/lib/lean').rglob('*.olean'))}
    products[str(LIBRARY.relative_to(ROOT))] = digest(LIBRARY)
    data = dict(format=1, root=str(ROOT), sources=before, products=products,
                toolchain=run(['lake', 'env', 'lean', '--version'], PACKAGE, log).strip())
    path.write_text(json.dumps(data, indent=2) + '\n')
    return data


def validate(path):
    data = json.loads(path.read_text())
    if data.get('format') != 1 or data.get('root') != str(ROOT) or data.get('sources') != source_identity():
        raise ValueError('native build source identity changed')
    products = data.get('products', {})
    expected = {str(p.relative_to(ROOT)) for p in (PACKAGE / '.lake/build/lib/lean').rglob('*.olean')}
    expected.add(str(LIBRARY.relative_to(ROOT)))
    if set(products) != expected or any(digest(ROOT / name) != value for name, value in products.items()):
        raise ValueError('native build products changed')
    toolchain = subprocess.check_output(['lake', 'env', 'lean', '--version'], cwd=PACKAGE, text=True).strip()
    if data.get('toolchain') != toolchain:
        raise ValueError('native build toolchain changed')
    return data


@dataclass(frozen=True)
class Driver:
    path: Path
    selector: str

    def __str__(self):
        return str(self.path)

    def read_bytes(self):
        return self.path.read_bytes()


def argv(binary):
    return [str(binary), binary.selector] if isinstance(binary, Driver) else [str(binary)]


def trace_directory():
    path = Path(os.environ[TRACE_ENV])
    if not path.is_absolute() or path.resolve().is_relative_to(ROOT):
        raise ValueError('select a fresh trace directory outside the checkout')
    return path


def trace_write(name, data):
    with (trace_directory() / name).open('xb') as stream:
        stream.write(data)
    return hashlib.sha256(data).hexdigest()


def run_driver(binary, log, *, payload=None, cwd=None, timeout):
    """Retain raw process I/O for the paired experiment before decoding it."""
    command = argv(binary)
    if TRACE_ENV not in os.environ:
        return subprocess.run(command, input=payload, cwd=cwd, text=True,
                              capture_output=True, timeout=timeout)
    executable = Path(command[0])
    identity = digest(executable)
    data = None if payload is None else payload.encode()
    files = {'stdin': trace_write('stdin', data or b'')}
    started = time.monotonic()
    result = subprocess.run(command, input=data, cwd=cwd, capture_output=True, timeout=timeout)
    elapsed = time.monotonic() - started
    files.update(stdout=trace_write('stdout', result.stdout), stderr=trace_write('stderr', result.stderr))
    if digest(executable) != identity:
        raise ValueError('native driver changed during execution')
    log.append(dict(trace='lean', command=command, seconds=elapsed, exit=result.returncode,
                    executable_sha256=identity, files=files))
    result.stdout = result.stdout.decode()
    result.stderr = result.stderr.decode()
    return result


def build(project, log, timeout=240, *, driver=None, shadow_small=False):
    """Select an explicitly bound regression driver, or compile freshly."""
    import native_driver_bundle
    if TRACE_ENV in os.environ:
        trace_directory().mkdir()
        trace_write('Main.lean', (project / 'Main.lean').read_bytes())
    if native_driver_bundle.ENVIRONMENT & os.environ.keys():
        return native_driver_bundle.selected(project, log, driver, shadow_small=shadow_small)
    return compile_driver(project, log, timeout)


def compile_driver(project, log, timeout=240, *, binding=None):
    """Compile fresh Main.lean; return its executable without running or accepting it."""
    binding = binding or os.environ.get(BUILD_ENV)
    if binding:
        data = validate(Path(binding))
        log.append(dict(native_build=str(binding), library_sha256=data['products'][str(LIBRARY.relative_to(ROOT))]))
    else:
        # A standalone invocation has no earlier runner build to share.
        run(['lake', 'build', 'QleisliKernel:static'], PACKAGE, log)
    source = project / 'Main.lean'
    generated = project / 'Main.c'
    binary = project / 'native-test'
    run(['lake', 'env', 'lean', '-DwarningAsError=true', '--root=' + str(project), '-c', str(generated), str(source)], PACKAGE, log, timeout)
    run(['lake', 'env', 'leanc', '-O3', '-o', str(binary), str(generated), str(LIBRARY)], PACKAGE, log, timeout)
    if binding:
        validate(Path(binding))
    log.append(dict(driver_source_sha256=digest(source), executable_sha256=digest(binary)))
    return binary
