#!/usr/bin/env python3
"""Portable release verifier. Python >=3.10, Git, and the pinned Lean/Elan.

Run from anywhere: python3 /path/to/release/verify.py
No historical runner, user-specific path, or project build cache is required.
"""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / 'LeanProjects/UedaTypeLinearization'
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
CHECKS = (('build', ['build', 'UedaTypeLinearization.ManuscriptUedaAssembly']), ('TestUedaEstimate', ['env', 'lean', 'TestUedaEstimate.lean']), ('AuditUedaEstimate', ['env', 'lean', 'AuditUedaEstimate.lean']), ('InspectUedaEstimate', ['env', 'lean', 'InspectUedaEstimate.lean']), ('AuditManuscriptReleaseAssembly', ['env', 'lean', 'AuditManuscriptReleaseAssembly.lean']), ('TestManuscriptReleaseAssembly', ['env', 'lean', 'TestManuscriptReleaseAssembly.lean']), ('AuditManuscriptSemantics', ['env', 'lean', 'AuditManuscriptSemantics.lean']))
def sha(path):
    h = hashlib.sha256()
    with Path(path).open('rb') as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b''):
            h.update(block)
    return h.hexdigest()

def read(path):
    return json.loads(Path(path).read_text(encoding='utf-8-sig'))

def save(path, obj):
    Path(path).write_text(json.dumps(obj, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')

def integrity():
    manifest = read(ROOT / 'SOURCE_MANIFEST.json')
    for name, digest in manifest.items():
        relative = Path(name)
        if relative.is_absolute() or '..' in relative.parts or ':' in name:
            raise RuntimeError(f'Unsafe manifest entry: {name}')
        if sha(ROOT / relative) != digest:
            raise RuntimeError(f'Source integrity mismatch: {name}')
    source_files = {str(p.relative_to(ROOT)).replace('\\', '/')
        for p in (ROOT / 'LeanProjects').rglob('*.lean') if '.lake' not in p.parts}
    expected = {name for name in manifest if name.endswith('.lean')}
    if source_files != expected:
        raise RuntimeError(f'Unexpected or missing Lean files: {source_files ^ expected}')
    for name in ('UedaTypeLinearization', 'SiegelMajorant'):
        folder = ROOT / 'LeanProjects' / name
        if (folder / 'lean-toolchain').read_text().strip() != TOOLCHAIN:
            raise RuntimeError(f'Toolchain pin changed in {name}')
        deps = read(folder / 'lake-manifest.json')['packages']
        mathlib = [p for p in deps if p['name'] == 'mathlib']
        if len(mathlib) != 1 or mathlib[0]['rev'] != MATHLIB:
            raise RuntimeError(f'Mathlib pin changed in {name}')
    return {'manifest_entries': len(manifest), 'lean_sources': len(source_files),
        'source_manifest_sha256': sha(ROOT / 'SOURCE_MANIFEST.json')}

def dependency_check(env):
    result = []
    for package in read(PROJECT / 'lake-manifest.json')['packages']:
        if package['type'] != 'git':
            continue
        folder = PROJECT / '.lake/packages' / package['name']
        def git(*args):
            return subprocess.check_output(['git', '-C', str(folder), *args],
                env=env, text=True, stderr=subprocess.STDOUT).strip()
        revision = git('rev-parse', 'HEAD')
        if revision != package['rev']:
            raise RuntimeError(f"Dependency pin mismatch: {package['name']}")
        if git('status', '--porcelain', '--untracked-files=no'):
            raise RuntimeError(f"Modified tracked dependency sources: {package['name']}")
        result.append({'name': package['name'], 'rev': revision,
            'tracked_sources_clean': True})
    return result

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--integrity-only', action='store_true',
        help='Verify source hashes without invoking Lean or accessing the network')
    parser.add_argument('--fetch-cache', action='store_true',
        help='Run lake exe cache get using the supplied lockfile before verification')
    parser.add_argument('--require-clean', action='store_true',
        help='Require no existing .lake/build for either owned project')
    args = parser.parse_args()
    checked = integrity()
    print(f"Source integrity passed: {checked['lean_sources']} Lean files.", flush=True)
    if args.integrity_only:
        return 0
    lake = shutil.which('lake')
    if lake is None:
        raise RuntimeError('lake is not on PATH; install Elan as described in REVERIFY.md')
    caches = {name: (ROOT / 'LeanProjects' / name / '.lake/build').exists()
        for name in ('UedaTypeLinearization', 'SiegelMajorant')}
    if args.require_clean and any(caches.values()):
        raise RuntimeError('Owned project build files exist; unpack a fresh copy for --require-clean')
    stamp = dt.datetime.now(dt.timezone.utc).strftime('%Y%m%dT%H%M%S_%fZ')
    out = ROOT / 'verification_runs' / stamp
    out.mkdir(parents=True, exist_ok=False)
    env = os.environ.copy()
    env.setdefault('LEAN_NUM_THREADS', '8')
    result = dict(schema_version=1, state='RUNNING', timestamp_utc=stamp,
        platform=platform.platform(), python=platform.python_version(),
        toolchain=TOOLCHAIN, mathlib_commit=MATHLIB, source_integrity=checked,
        owned_build_cache_present_at_start=caches, dependencies=[], commands=[],
        remaining_classical_backgrounds=18, remaining_literature_estimates=0,
        background_theorems_all_formalized=False,
        scope='Conditional manuscript Theorems 1.1 and 1.2; see ASSUMPTIONS.md')
    save(out / 'RESULT.json', result)
    try:
        def execute(label, command):
            logfile = out / (label + '.log')
            started = time.monotonic()
            print(f"Running {label}: {' '.join(command)}", flush=True)
            with logfile.open('w', encoding='utf-8') as stream:
                proc = subprocess.Popen([lake, *command], cwd=PROJECT, env=env,
                    stdout=stream, stderr=subprocess.STDOUT)
                # Bounded waits leave progress visible on slow cold builds.
                while True:
                    try:
                        code = proc.wait(timeout=30)
                        break
                    except subprocess.TimeoutExpired:
                        print(f'{label}: running; log {logfile.relative_to(ROOT)}', flush=True)
            item = dict(label=label, command=['lake', *command], exit_code=code,
                duration_seconds=round(time.monotonic() - started, 3),
                log=logfile.name, log_sha256=sha(logfile))
            result['commands'].append(item)
            save(out / 'RESULT.json', result)
            if code:
                print('\n'.join(logfile.read_text(encoding='utf-8', errors='replace').splitlines()[-35:]))
                raise RuntimeError(f'{label} failed with exit code {code}')
            print(f'{label}: passed ({item["duration_seconds"]} s)', flush=True)
        execute('lean_version', ['env', 'lean', '--version'])
        version = (out / 'lean_version.log').read_text(encoding='utf-8')
        if 'version 4.37.0-rc1' not in version:
            raise RuntimeError(f'Unexpected compiler version: {version}')
        if args.fetch_cache:
            execute('dependency_cache', ['exe', 'cache', 'get'])
        result['dependencies'] = dependency_check(env)
        save(out / 'RESULT.json', result)
        for label, command in CHECKS:
            execute(label, command)
        result['source_integrity_after'] = integrity()
        if result['source_integrity_after'] != checked:
            raise RuntimeError('Sources changed while verification was running')
        result.update(state='PASSED', formal_checks=len(CHECKS),
            bg019_proved=True, reference_metric_transfer_proved=True, ueda_analytic_estimate_proved=True,
            manuscript_theorems_complete_under_explicit_backgrounds=True,
            allowed_axioms=['propext', 'Classical.choice', 'Quot.sound'])
    except Exception as exc:
        result.update(state='FAILED', error=str(exc),
            manuscript_theorems_complete_under_explicit_backgrounds=False)
        save(out / 'RESULT.json', result)
        print(f'FAILED: {exc}; evidence: {out}', file=sys.stderr)
        return 1
    save(out / 'RESULT.json', result)
    print(f'PASSED: {len(CHECKS)} formal checks; evidence: {out}', flush=True)
    return 0

if __name__ == '__main__':
    raise SystemExit(main())
