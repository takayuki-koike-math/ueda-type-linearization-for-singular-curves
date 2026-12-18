#!/usr/bin/env python3
"""Portable release verifier. Python >=3.10, Git, and the pinned Lean/Elan.

Run from anywhere: python3 /path/to/release/verify.py
No historical runner, user-specific path, or project build cache is required.
"""
from __future__ import annotations

import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT / 'LeanProjects/UedaTypeLinearization'
TOOLCHAIN = 'leanprover/lean4:v4.37.0-rc1'
MATHLIB = '31ce06eaadf4a200c0e1407c5f10953cf606b8f8'
ANNS = 'edf3c31f61e1a49cb22970c746db82ac55ab1f6c'
ANNS_URL = 'https://github.com/takayuki-koike-math/anns-lean.git'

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
    pins = [p for p in read(PROJECT / 'lake-manifest.json')['packages'] if p['name'] == 'anns']
    if len(pins) != 1 or pins[0]['rev'] != ANNS or pins[0]['inputRev'] != ANNS or pins[0]['url'] != ANNS_URL:
        raise RuntimeError('Unexpected ANNS revision or URL')
    if f'rev = "{ANNS}"' not in (PROJECT / 'lakefile.toml').read_text(encoding='utf8'):
        raise RuntimeError('The project must require the exact ANNS commit')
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

if __name__ == '__main__':
    # The original entry point now runs the full publication verifier.
    sys.dont_write_bytecode = True
    from verify_publication import main
    raise SystemExit(main())
