#!/usr/bin/env python3
"""Plan/synchronize product versions and review exact-source binding updates.

No dependency versions, public surfaces, theorem types or proof gates are inferred.
Copyright 2026 Qleisli Project Contributors. SPDX-License-Identifier: Apache-2.0
"""
import argparse
import difflib
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

from check_production_coverage import surface_identity
from check_verification_inventory import INVENTORY, checking_source_paths, public_surface
from current_metadata import COVERAGE, read_json, write_bytes as write_metadata_bytes

ROOT = Path(__file__).resolve().parents[1]
MANIFESTS = {'Cargo.toml': 'package', 'lean/lakefile.toml': '',
             'lean-kernel/lakefile.toml': '', 'qptl/lakefile.toml': '', 'python/pyproject.toml': 'project',
             'stdlib/Qlirgo.toml': 'qrate', 'research/semantic-kernel/Cargo.toml': 'package'}
GMP_PILOT = 'research/rinf-scalar-gmp'
# The production GMP crates (#823) moved out of the pilot into their own workspace.
GMP_CRATES = 'rinf-gmp'
GMP_BACKEND = f'{GMP_CRATES}/backend'
GMP_ARITHMETIC = f'{GMP_CRATES}/arithmetic'
# Product versions must have the same ordering in SemVer and Python packaging.
# An unnumbered stage normalizes to a0/b0/rc0, so numbered stages start at one.
# Attached digits (alpha10), aliases and arbitrary SemVer identifiers are not
# shared release selectors; build metadata is not a product release selector.
PRODUCT_VERSION = (r'0\.(?:0|[1-9][0-9]*)\.(?:0|[1-9][0-9]*)'
                   r'(?:-(?:alpha|beta|rc)(?:\.[1-9][0-9]*)?)?')
# Never replace only the stable prefix of a prerelease or malformed version.
VERSION_SLOT = PRODUCT_VERSION + r'(?![\w.+-])'


def digest(data):
    return hashlib.sha256(data).hexdigest()


def replace_version(text, section, version):
    parts = re.split(r'(?m)^(\[[^\n]+\]\s*\n)', text)
    index = 0 if not section else next((i + 1 for i in range(1, len(parts), 2)
                                     if parts[i].strip() == '[' + section + ']'), None)
    if index is None:
        raise ValueError('missing version section ' + section)
    parts[index], count = re.subn(r'(?m)^(version\s*=\s*)"[^"\n]+"', lambda m: m[1] + json.dumps(version), parts[index])
    if count != 1:
        raise ValueError('expected one product version in ' + section)
    return ''.join(parts)


def version_plan(root, version):
    if not re.fullmatch(PRODUCT_VERSION, version):
        raise ValueError('expected 0.y.z or 0.y.z-{alpha,beta,rc}[.N] with N >= 1; '
                         'product versions must share SemVer/Python ordering')
    manifests = dict(MANIFESTS)
    lock_products = {'Cargo.lock': ('qleisli',)}
    # The v0.3.1 source predates the isolated GMP pilot and crates.
    crates = ()
    for directory, name in ((GMP_BACKEND, 'qleisli-gmp'), (GMP_ARITHMETIC, 'qleisli-rinf-gmp')):
        if (root / directory).exists():
            manifests[f'{directory}/Cargo.toml'] = 'package'
            crates += (name,)
    if crates:
        lock_products[f'{GMP_CRATES}/Cargo.lock'] = crates
        # The root lock carries them once the compiler's wide feature depends on them (#823 D8).
        if 'qleisli-rinf-gmp' in tomllib.loads((root / 'Cargo.toml').read_text()).get('dependencies', {}):
            lock_products['Cargo.lock'] = ('qleisli', *crates)
    if (root / GMP_PILOT).exists():
        manifests[f'{GMP_PILOT}/Cargo.toml'] = 'package'
        # The pilot path-depends on the crates, so its lock carries their versions too.
        lock_products[f'{GMP_PILOT}/Cargo.lock'] = ('qleisli', 'qleisli-rinf-gmp-pilot', *crates)
    changes = {}
    for name, section in manifests.items():
        text = (root / name).read_text()
        # Parse first: malformed TOML must not be repaired by textual replacement.
        tomllib.loads(text)
        changes[name] = replace_version(text, section, version)
    for name, products in lock_products.items():
        text = (root / name).read_text()
        packages = tomllib.loads(text)['package']
        chunks = text.split('[[package]]')
        if len(chunks) != len(packages) + 1:
            raise ValueError(f'cannot locate package tables in {name}')
        for product in products:
            matches = [i for i, package in enumerate(packages, 1)
                       if package.get('name') == product and 'source' not in package]
            if len(matches) != 1:
                raise ValueError(f'expected one local {product} package in {name}')
            chunks[matches[0]] = replace_version(chunks[matches[0]], '', version)
        changes[name] = '[[package]]'.join(chunks)
    text = (root / 'python/qleisli/__init__.py').read_text()
    changes['python/qleisli/__init__.py'], count = re.subn(r'(?m)^__version__ = "[^"\n]+"', '__version__ = ' + json.dumps(version), text)
    if count != 1:
        raise ValueError('expected one Python runtime version')
    name = 'lean-kernel/Protocol/Product.lean'
    if (root / name).is_file():
        text, count = re.subn(r'(?m)^(def productVersion : String := )"[^"\n]+"',
                             lambda m: m[1] + json.dumps(version), (root / name).read_text())
        if count != 1:
            raise ValueError('expected one native product version')
        changes[name] = text
    # Only current version slots; never rewrite release history or
    # published versions. The source-doc URLs are an exact version-only edit.
    patterns = {
        'README.md': [(r'(Development version: )' + VERSION_SLOT, r'\g<1>' + version)],
        'README.crates.md': [(r'(Package version: \*\*)' + VERSION_SLOT, r'\g<1>' + version)],
        'python/README.md': [(r'(separately installed Qleisli )' + VERSION_SLOT + r'( Rust)', r'\g<1>' + version + r'\g<2>')],
        'src/lib.rs': [],
    }
    for name, rules in patterns.items():
        if not (root / name).is_file():
            continue  # Missing required public docs are diagnosed by check_docs.
        text = (root / name).read_text()
        for pattern, replacement in rules:
            text, count = re.subn(pattern, replacement, text)
            if count != 1:
                raise ValueError('expected one current version slot: ' + name + ': ' + pattern)
        if name in {'README.crates.md', 'src/lib.rs'}:
            text = re.sub(r'(https://github.com/MGYamada/Qleisli/blob/v)' + VERSION_SLOT + '/',
                          r'\g<1>' + version + '/', text)
        changes[name] = text
    return {name: text for name, text in changes.items() if text != (root / name).read_text()}


def source_base(root, commit):
    if not re.fullmatch(r'[0-9a-f]{40}', commit):
        raise ValueError('--inventory-base requires an exact Git commit')
    result = subprocess.run(['git', '--no-replace-objects', 'rev-parse', '--verify',
                             '--end-of-options', commit + '^{commit}'], cwd=root, capture_output=True)
    if result.returncode or result.stdout.strip() != commit.encode():
        raise ValueError('--inventory-base does not identify a commit in the source repository')
    return commit


def record_surface(row, name, proposed, expected):
    if not name.endswith('.rs'):
        return
    try:
        actual = public_surface(proposed.decode('utf-8'))
    except ValueError as error:
        row.update(classification='surface-review-required', surface_error=str(error))
        return
    if actual != expected:
        row.update(classification='surface-review-required',
                   surface_change=dict(recorded=expected, proposed=actual))


def record_bound_diff(root, row, name, proposed, base):
    reference = base or 'HEAD'
    result = subprocess.run(['git', '--no-replace-objects', 'show', f'{reference}:{name}'],
                            cwd=root, capture_output=True)
    if result.returncode and base is None:
        return
    baseline = digest(result.stdout) if result.returncode == 0 else None
    bound = baseline == row['before_sha256']
    row.update(diff_base=base or 'git HEAD', diff_base_sha256=baseline, diff_base_matches_binding=bound)
    if bound:
        try:
            before, after = (data.decode('utf-8').splitlines(True) for data in (result.stdout, proposed))
        except UnicodeError:
            row['diff_error'] = 'source bytes are not valid UTF-8'
        else:
            row['diff'] = ''.join(difflib.unified_diff(before, after, fromfile=f'{reference}:{name}', tofile=name))


def inventory_plan(root, replacements, reviewed, *, base=None):
    data = read_json(root, INVENTORY)
    sources = {row['path']: row for row in data['sources']}
    if set(reviewed) - sources.keys():
        raise ValueError('review names a file outside the existing inventory')
    rows = []
    for name, source in sources.items():
        path = root / name
        if not path.is_file():
            row = dict(path=name, group=source['group'], before_sha256=source['sha256'],
                       current_sha256=None, after_sha256=None,
                       classification='source-removal-review-required')
            record_bound_diff(root, row, name, b'', base)
            rows.append(row)
            continue
        current = path.read_bytes()
        proposed = replacements[name].encode() if name in replacements else current
        new = digest(proposed)
        if source['sha256'] == new:
            continue
        # Version-only is an exact transformation of a still-bound current file.
        current_sha256 = digest(current)
        version_only = name in replacements and current_sha256 == source['sha256']
        approval = 'version-only' if version_only else 'reviewed' if name in reviewed else 'review-required'
        row = dict(path=name, group=source['group'], before_sha256=source['sha256'], current_sha256=current_sha256,
                   after_sha256=new, classification=approval)
        record_surface(row, name, proposed, source['surface'])
        record_bound_diff(root, row, name, proposed, base)
        rows.append(row)
        if row['classification'] in {'version-only', 'reviewed'}:
            source['sha256'] = new
    for name in sorted(checking_source_paths(root) - sources.keys()):
        actual = digest((root / name).read_bytes())
        rows.append(dict(path=name, before_sha256=None, current_sha256=actual, after_sha256=actual,
                         classification='unlisted-source-review-required'))
    return data, rows


def coverage_plan(root, version, inventory, review):
    coverage = read_json(root, COVERAGE)
    if coverage['format'] != 'qleisli.vm29-coverage' or coverage['version'] != 2:
        raise ValueError('unknown VM29 coverage format')
    development = coverage['validation']['current_development']
    old_version = development['version']
    version_only = {row['path']: row['after_sha256'] for row in review
                    if row['classification'] == 'version-only'}
    if old_version == version and not version_only:
        return None, None

    bound_surface = coverage['surface_sha256']
    new_surface = surface_identity(inventory)
    if new_surface != bound_surface:
        previous = read_json(root, INVENTORY)
        old_surface = surface_identity(previous)
        for source in previous['sources']:
            if source['path'] in version_only:
                source['sha256'] = version_only[source['path']]
        if bound_surface != old_surface or new_surface != surface_identity(previous):
            raise ValueError('review VM29 coverage before synchronizing the product version')
    if old_version == version and bound_surface == new_surface:
        return None, None
    if development['status'] != 'unpublished' or not re.fullmatch(PRODUCT_VERSION, old_version):
        raise ValueError('expected a valid unpublished product version in VM29 coverage')

    development['version'] = version
    coverage['surface_sha256'] = new_surface
    return coverage, dict(path=COVERAGE, before_version=old_version, after_version=version,
                          before_surface_sha256=bound_surface, after_surface_sha256=new_surface)


def current_metadata_json(data):
    """Readable current inventory/coverage rows without changing data or order.

    Keep top-level sections indented. Compact nested rows/cells up to 480
    UTF-8 bytes and wrap larger records between complete child entries.
    Source rows retain their established single line layout; individual JSON
    strings are never split. This is not used for reports or historical records.
    """
    def render(value, path=(), depth=0):
        compact = json.dumps(value, separators=(',', ':'), ensure_ascii=False)
        if not isinstance(value, (dict, list)) or not value:
            return compact
        source_row = len(path) == 2 and path[0] == 'sources'
        if source_row or (depth >= 2 and len(compact.encode('utf-8')) <= 480):
            return compact
        indent = '  ' * depth
        if isinstance(value, list):
            opening, closing = '[', ']'
            rows = [render(item, path + (index,), depth + 1)
                    for index, item in enumerate(value)]
        else:
            opening, closing = '{', '}'
            separator = ':' if depth >= 2 else ': '
            rows = [json.dumps(key, ensure_ascii=False) + separator +
                    render(item, path + (key,), depth + 1) for key, item in value.items()]
        lines = []
        for row in rows:
            # Reserve two bytes for a closing delimiter and the parent comma.
            # Multiline children and indivisible long strings stay separate.
            if (depth >= 2 and lines and '\n' not in lines[-1] and '\n' not in row
                    and len((lines[-1] + ',' + row).encode('utf-8')) <= 478):
                lines[-1] += ',' + row
            else:
                lines.append(indent + '  ' + row)
        if depth >= 2:
            lines[0] = opening + lines[0].lstrip()
            lines[-1] += closing
            return ',\n'.join(lines)
        return opening + '\n' + ',\n'.join(lines) + '\n' + indent + closing
    return render(data) + '\n'

def inventory_json(data):
    return current_metadata_json(data)


def command(argv, root, report):
    result = subprocess.run(argv, cwd=root, capture_output=True, text=True)
    report['commands'].append(dict(command=argv, exit_code=result.returncode, stdout=result.stdout, stderr=result.stderr))
    if result.returncode:
        raise ValueError('check failed: ' + ' '.join(argv))


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=ROOT)
    parser.add_argument('--version', help='defaults to the authoritative Cargo product version')
    parser.add_argument('--write', action='store_true', help='apply the displayed synchronization plan')
    parser.add_argument('--review-source', action='append', default=[], metavar='PATH', help='acknowledge a reviewed existing source change; never inferred from surface equality')
    parser.add_argument('--inventory-base', metavar='COMMIT', help='exact Git commit supplying recorded source bytes for review diffs')
    parser.add_argument('--refresh-registry', action='store_true', help='rebuild, audit, replay and regenerate the theorem registry after synchronization')
    parser.add_argument('--report', type=Path, required=True)
    args = parser.parse_args(argv)
    report = dict(format=1, status='failed', commands=[])
    try:
        root = args.root.resolve()
        version = args.version or tomllib.loads((root / 'Cargo.toml').read_text())['package']['version']
        replacements = version_plan(root, version)
        base = source_base(root, args.inventory_base) if args.inventory_base is not None else None
        if base is not None:
            report['inventory_base'] = base
        inventory, review = inventory_plan(root, replacements, args.review_source, base=base)
        report.update(version=version, source_review=review, changes=[dict(path=name,
                      before_sha256=digest((root/name).read_bytes()), after_sha256=digest(text.encode()),
                      diff=''.join(difflib.unified_diff((root/name).read_text().splitlines(True), text.splitlines(True), fromfile=name, tofile=name)))
                      for name, text in replacements.items()])
        if base is not None:
            unbound = [row['path'] for row in review if row.get('diff_base_matches_binding') is False]
            if unbound:
                raise ValueError('inventory base does not contain recorded source bytes: ' + ', '.join(unbound))
        structural = [row['path'] for row in review if row['classification'] in {
            'surface-review-required', 'source-removal-review-required', 'unlisted-source-review-required',
        }]
        if structural:
            raise ValueError('edit/review the source inventory explicitly: ' + ', '.join(structural))
        coverage, coverage_update = coverage_plan(root, version, inventory, review)
        if coverage_update:
            report['coverage_update'] = coverage_update
        if args.refresh_registry and not args.write:
            raise ValueError('--refresh-registry requires --write')
        if args.write:
            if any(row['classification'] == 'review-required' for row in review):
                raise ValueError('review source changes before writing; inspect source_review and pass --review-source PATH')
            for name, text in replacements.items():
                (root / name).write_text(text)
            if review:
                write_metadata_bytes(root, INVENTORY, inventory_json(inventory).encode('utf-8'))
            if coverage_update:
                write_metadata_bytes(root, COVERAGE, current_metadata_json(coverage).encode('utf-8'))
            if args.refresh_registry:
                command([sys.executable, 'scripts/check_schema_registry.py', '--write'], root, report)
            command([sys.executable, 'scripts/check_verification_inventory.py'], root, report)
            if coverage_update:
                command([sys.executable, 'scripts/check_production_coverage.py'], root, report)
            command([sys.executable, 'scripts/check_schema_registry.py', '--source-only'], root, report)
            command([sys.executable, 'scripts/check_docs.py'], root, report)
            command([sys.executable, 'scripts/check_editions.py'], root, report)
        report['status'] = 'passed' if args.write else 'planned'
    except (OSError, ValueError, KeyError, TypeError) as error:
        report['error'] = str(error)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    args.report.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: v for k, v in report.items() if k not in {'changes', 'commands', 'source_review'}}, indent=2))
    return int(report['status'] == 'failed')


if __name__ == '__main__':
    sys.exit(main())
