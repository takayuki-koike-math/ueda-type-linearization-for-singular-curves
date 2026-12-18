#!/usr/bin/env python3
"""Verify the Round 85 repository. Python 3.10+, Git, Elan."""
from pathlib import Path
import argparse,datetime,json,os,shutil,subprocess,sys,time
sys.dont_write_bytecode=True
import verify as baseline
ROOT=Path(__file__).resolve().parent
PROJECT=ROOT/'LeanProjects/UedaTypeLinearization'
ADDON=ROOT/'verification/round84'
FINAL=ROOT/'verification/round85'
EXPECTED_NAMES = [
    'Ueda.Manuscript.theorem_1_1_normalization_foundations_from_anns',
    'Ueda.Manuscript.theorem_1_1_normalization_foundations_arbitrary_from_anns',
    'Ueda.Manuscript.theorem_1_2_riemann_from_anns',
    'Ueda.Manuscript.theorem_1_2_riemann_arbitrary_from_anns',
]

def inventory():
    info = baseline.read(ROOT/'ASSUMPTIONS2_STANDARD.json')
    if (info['round'] != 85 or info['external'] or info['remaining_classical_count']
            or info['remaining_literature_count'] or info['new_standard_inputs']
            or info['anns']['commit'] != baseline.ANNS
            or [x['name'] for x in info['endpoints']] != EXPECTED_NAMES
            or any(x['inputs'] for x in info['endpoints'])
            or any(info['effective_external_inputs_round85'].values())):
        raise RuntimeError('Unexpected Round 85 dependency inventory')
    for row in [*info['endpoints'],info['audit']]:
        path = ROOT/row['source_file']
        if not path.resolve().is_relative_to(PROJECT.resolve()) or baseline.sha(path)!=row['source_sha256']:
            raise RuntimeError('Source digest mismatch: ' + row['source_file'])
        if 'declaration_line' in row:
            line = path.read_text(encoding='utf8').splitlines()[row['declaration_line']-1]
            if row['name'].split('.')[-1] not in line:
                raise RuntimeError('Stale declaration location: ' + row['name'])
    # The Round 84 runner also checks a superseded umbrella and Lake configuration.
    # Check all its original Lean implementation and test files here instead.
    old = baseline.read(ADDON/'BASE_SOURCE_MANIFEST.json')
    keep = {k: v for k,v in old.items() if k.endswith('.lean')
            and k != 'LeanProjects/UedaTypeLinearization/UedaTypeLinearization.lean'}
    keep.update({'LeanProjects/UedaTypeLinearization/'+k:v
                 for k,v in baseline.read(ADDON/'ADDITIONS.json').items()})
    if len(keep)!=620 or any(baseline.sha(ROOT/k)!=h for k,h in keep.items()):
        raise RuntimeError('Round 84 sources changed')
    return len(keep)


def integrity():
    result=baseline.integrity()
    for name,digest in baseline.read(ROOT/'PUBLICATION_MANIFEST.json').items():
        p=Path(name)
        if p.is_absolute() or '..' in p.parts or ':' in name:
            raise RuntimeError('Unsafe path: '+name)
        if baseline.sha(ROOT/p)!=digest:
            raise RuntimeError('Publication integrity mismatch: '+name)
    result["unchanged_round84_lean_files"]=inventory()
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--integrity-only',action='store_true')
    ap.add_argument('--fetch-cache',action='store_true')
    ap.add_argument('--require-clean',action='store_true')
    ap.add_argument('--audit-only',action='store_true',
        help='Use already built modules to run the root checks and audits, skipping lake build')
    args=ap.parse_args()
    if args.audit_only and (args.require_clean or args.fetch_cache):
        ap.error('--audit-only requires an existing build')
    checked=integrity()
    print('PUBLICATION SOURCE INTEGRITY PASSED: '+str(checked),flush=True)
    if args.integrity_only:return 0
    lake=shutil.which('lake')
    if not lake:raise RuntimeError('lake is not on PATH; see REVERIFY_JA.md')
    caches={p:(ROOT/'LeanProjects'/p/'.lake/build').exists() for p in ('UedaTypeLinearization','SiegelMajorant')}
    if args.require_clean and any(caches.values()):
        raise RuntimeError('Owned build cache exists; unpack a fresh copy for --require-clean')
    out=ROOT/'publication_verification_runs'/datetime.datetime.now(datetime.timezone.utc).strftime('%Y%m%dT%H%M%S_%fZ')
    out.mkdir(parents=True)
    env=os.environ.copy();env.setdefault('LEAN_NUM_THREADS','8')
    result=dict(state='RUNNING',round=85,remaining_classical_backgrounds=0,remaining_ueda_estimates=0,
        endpoints=EXPECTED_NAMES,theorem_1_1_inputs=[],theorem_1_2_inputs=[],
        a03_proved=True,a04_required=False,general_a04_proved=False,c12_fully_proved=True,
        anns_commit=baseline.ANNS,source_integrity=checked,owned_build_cache_present_at_start=caches,
        owned_full_clean_build=not any(caches.values()) and not args.audit_only,
        audit_only=args.audit_only,full_compiler_mathlib_bootstrap=False,commands=[])
    baseline.save(out/'RESULT.json',result)
    try:
        def execute(label,cmd,cwd):
            log=out/(label+'.log');start=time.monotonic()
            print('Running '+label,flush=True)
            with log.open('w',encoding='utf-8') as stream:
                proc=subprocess.Popen(cmd,cwd=cwd,env=env,stdout=stream,stderr=subprocess.STDOUT)
                while True:
                    try:code=proc.wait(timeout=30);break
                    except subprocess.TimeoutExpired:print(label+': still running',flush=True)
            result['commands'].append(dict(label=label,command=list(map(str,cmd)),exit_code=code,
                elapsed_seconds=round(time.monotonic()-start,3),log=log.name,log_sha256=baseline.sha(log)))
            baseline.save(out/'RESULT.json',result)
            if code:raise RuntimeError('Failed '+label+'; see '+str(log))
        execute('lean_version',[lake,'env','lean','--version'],PROJECT)
        if 'version 4.37.0-rc1' not in (out/'lean_version.log').read_text():
            raise RuntimeError('Incorrect Lean version')
        if args.fetch_cache:execute('dependency_cache',[lake,'exe','cache','get'],PROJECT)
        result['dependencies']=baseline.dependency_check(env)
        module_count=0;root_count=0
        for project in ('SiegelMajorant','UedaTypeLinearization'):
            folder=ROOT/'LeanProjects'/project
            modules=[project]+sorted('.'.join(p.relative_to(folder).with_suffix('').parts)
                for p in (folder/project).rglob('*.lean'))
            module_count+=len(modules)
            if not args.audit_only:
                execute('all_modules_'+project,[lake,'build',*modules],folder)
            for p in sorted(folder.glob('*.lean')):
                if p.name==project+'.lean':continue
                root_count+=1
                execute(project+'_'+p.stem,[lake,'env','lean',p.name],folder)
        if (module_count,root_count)!=(616,12):
            raise RuntimeError(f'Unexpected project inventory: {module_count}, {root_count}')
        for label in ['AuditNormalization84','AuditNormalizationConstructions84','AuditInherited83','AuditClassicalInputs84']:
            execute(label,[lake,'env','lean',str(ADDON/'audits'/(label+'.lean'))],PROJECT)
        execute('AuditAllSources85',[lake,'env','lean',str(FINAL/'AuditAllSources85.lean')],PROJECT)
        matches=(out/'UedaTypeLinearization_AuditANNSFinal.log').read_text(encoding='utf8')
        if matches.count('Round 84 match')!=4 or not all(name in matches for name in EXPECTED_NAMES):
            raise RuntimeError('Final theorem comparison incomplete')
        if '616 modules' not in (out/'AuditAllSources85.log').read_text(encoding='utf8'):
            raise RuntimeError('Incomplete source audit')
        result['dependencies_after']=baseline.dependency_check(env)
        if result['dependencies_after']!=result['dependencies']:raise RuntimeError('Dependencies changed')
        if integrity()!=checked:raise RuntimeError('Sources changed')
        result.update(state='PASSED',library_module_count=module_count,root_check_count=root_count,
            classical_input_count=0,allowed_axioms=['propext','Classical.choice','Quot.sound'])
    except Exception as exc:
        result.update(state='FAILED',error=str(exc));raise
    finally:baseline.save(out/'RESULT.json',result)
    print('ROUND85 PUBLICATION VERIFICATION PASSED: '+str(out),flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
