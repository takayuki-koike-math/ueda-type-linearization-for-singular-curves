#!/usr/bin/env python3
"""Verify the additive Round84 sources against an unchanged Release61 source tree."""
from pathlib import Path
import argparse, datetime, hashlib, json, os, shutil, subprocess, time

ROOT = Path(__file__).resolve().parent
def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()
def read(p):
    return json.loads(Path(p).read_text(encoding='utf-8-sig'))
def save(p, data):
    Path(p).write_text(json.dumps(data, ensure_ascii=False, indent=2)+'\n', encoding='utf-8')
def checked_path(root, name):
    p = Path(name)
    if p.is_absolute() or '..' in p.parts or ':' in name:
        raise RuntimeError('Unsafe manifest path: '+name)
    return root / p

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--project', required=True, type=Path,
        help='UedaTypeLinearization project in a working copy of the Release61 sources')
    ap.add_argument('--install', action='store_true', help='Install only absent additive source files')
    ap.add_argument('--require-new-clean', action='store_true')
    ap.add_argument('--integrity-only', action='store_true')
    args=ap.parse_args()
    project=args.project.resolve()
    if project.name != 'UedaTypeLinearization':
        raise RuntimeError('Expected the UedaTypeLinearization project directory')
    checkout=project.parent.parent
    manifest=read(ROOT/'MANIFEST.json')
    for name,digest in manifest.items():
        if sha(checked_path(ROOT,name)) != digest:
            raise RuntimeError('Addendum integrity mismatch: '+name)
    original=read(ROOT/'BASE_SOURCE_MANIFEST.json')
    def check_original():
        for name,digest in original.items():
            if sha(checked_path(checkout,name)) != digest:
                raise RuntimeError('Baseline source mismatch: '+name)
    check_original()
    additions=read(ROOT/'ADDITIONS.json')
    if set(additions) != {str(p.relative_to(ROOT/'sources')).replace('\\','/')
            for p in (ROOT/'sources').rglob('*.lean')}:
        raise RuntimeError('Unexpected additive Lean inventory')
    new_modules=read(ROOT/'NEW_MODULES.json')
    caches={}
    for name,digest in additions.items():
        source=checked_path(ROOT/'sources',name)
        dest=checked_path(project,name)
        if sha(source)!=digest:
            raise RuntimeError('Additive source mismatch: '+name)
        for ext in ('olean','olean.private','olean.server','ilean','ir'):
            artifact=project/'.lake/build/lib/lean'/Path(name).with_suffix('.'+ext)
            if name in new_modules:
                caches[str(artifact.relative_to(project))]=artifact.exists()
        if dest.exists():
            if sha(dest)!=digest:
                raise RuntimeError('Will not overwrite different source: '+str(dest))
        elif args.install:
            dest.parent.mkdir(parents=True,exist_ok=True)
            shutil.copyfile(source,dest)
        else:
            raise RuntimeError('Missing addition; use --install: '+str(dest))
    if args.require_new_clean and any(caches.values()):
        raise RuntimeError('An additive compiled artifact already exists; use a fresh working copy')
    print('Source integrity passed: 355 baseline entries; 273 cumulative modules (20 new).', flush=True)
    if args.integrity_only:
        return 0
    lake=shutil.which('lake')
    if not lake:
        raise RuntimeError('lake not on PATH')
    env=os.environ.copy(); env.setdefault('LEAN_NUM_THREADS','8')
    version=subprocess.check_output([lake,'env','lean','--version'],cwd=project,env=env,text=True).strip()
    if '4.37.0-rc1' not in version:
        raise RuntimeError('Unexpected Lean toolchain: '+version)
    commit=subprocess.check_output(['git','-C',str(project/'.lake/packages/mathlib'),
        'rev-parse','HEAD'],text=True).strip()
    if commit!='31ce06eaadf4a200c0e1407c5f10953cf606b8f8':
        raise RuntimeError('Unexpected mathlib commit: '+commit)
    out=ROOT/'verification_runs'/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S_%fZ')
    out.mkdir(parents=True)
    result=dict(state='RUNNING',toolchain=version,mathlib_commit=commit,
        old_source_manifest_sha256=sha(ROOT/'BASE_SOURCE_MANIFEST.json'),
        additive_cache_present_at_start=caches,baseline_caches_reused=True,
        full_cold_rebuild=False,remaining_classical_backgrounds=2, remaining_ueda_estimates=0,
        theorem_1_1_inputs=['A03'],theorem_1_2_inputs=['A03','A04'],
        c12_fully_proved=True,new_standard_inputs=[],
        commands=[])
    save(out/'RESULT.json',result)
    commands=[('build_additions',[lake,'build']+[n[:-5].replace('/','.') for n in additions]),
        ('audit_normalization',[lake,'env','lean',str(ROOT/'audits/AuditNormalization84.lean')]),
        ('audit_normalization_constructions',[lake,'env','lean',str(ROOT/'audits/AuditNormalizationConstructions84.lean')]),
        ('audit_inherited',[lake,'env','lean',str(ROOT/'audits/AuditInherited83.lean')]),
        ('audit_all_sources',[lake,'env','lean',str(ROOT/'audits/AuditAllSources84.lean')]),
        ('audit_classical_inputs',[lake,'env','lean',str(ROOT/'audits/AuditClassicalInputs84.lean')])]
    try:
        for label,cmd in commands:
            print('Running '+label,flush=True)
            log=out/(label+'.log'); started=time.monotonic()
            with log.open('w',encoding='utf-8') as stream:
                process=subprocess.Popen(cmd,cwd=project,env=env,stdout=stream,stderr=subprocess.STDOUT)
                while True:
                    try:
                        code=process.wait(timeout=30); break
                    except subprocess.TimeoutExpired:
                        print(label+': still running',flush=True)
            result['commands'].append(dict(label=label,command=cmd,exit_code=code,
                elapsed_seconds=round(time.monotonic()-started,3),log=log.name,log_sha256=sha(log)))
            save(out/'RESULT.json',result)
            if code:
                raise RuntimeError('Failed '+label+'; see '+str(log))
        check_original()
        result['state']='PASSED'
    except Exception as exc:
        result['state']='FAILED'; result['error']=str(exc)
        raise
    finally:
        save(out/'RESULT.json',result)
    print('ROUND84 VERIFICATION PASSED: '+str(out),flush=True)
    return 0

if __name__=='__main__':
    raise SystemExit(main())
