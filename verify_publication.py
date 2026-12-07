#!/usr/bin/env python3
"""Verify the assembled Round84 repository. Python 3.10+, Git, Elan."""
from pathlib import Path
import argparse,datetime,json,os,shutil,subprocess,sys,time
sys.dont_write_bytecode=True
import verify as baseline
ROOT=Path(__file__).resolve().parent
PROJECT=ROOT/'LeanProjects/UedaTypeLinearization'
ADDON=ROOT/'verification/round84'

def integrity():
    result=baseline.integrity()
    for name,digest in baseline.read(ROOT/'PUBLICATION_MANIFEST.json').items():
        p=Path(name)
        if p.is_absolute() or '..' in p.parts or ':' in name:
            raise RuntimeError('Unsafe path: '+name)
        if baseline.sha(ROOT/p)!=digest:
            raise RuntimeError('Publication integrity mismatch: '+name)
    return result

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--integrity-only',action='store_true')
    ap.add_argument('--fetch-cache',action='store_true')
    ap.add_argument('--require-clean',action='store_true')
    args=ap.parse_args()
    checked=integrity()
    subprocess.run([sys.executable,str(ADDON/'verify_additions.py'),'--project',str(PROJECT),
        '--integrity-only'],check=True)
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
    result=dict(state='RUNNING',remaining_classical_backgrounds=2, remaining_ueda_estimates=0,
        theorem_1_1_inputs=['A03'],theorem_1_2_inputs=['A03','A04'],
        c12_fully_proved=True,c12_removed_from_theorem_1_2=True,c12_removed_from_theorem_1_1=True,local_finite_disc_presentations_proved=True,
        c06_inputs=[],c08_inputs=[],oka_first_analytic_relations_proved=True,categorical_oka_first_bridge_proved=True,a02_removed=True,c13_discharged=True,c14_discharged=True,c15_discharged=True,c18_discharged=True,c16_discharged=True,c16_inputs=[],c17_discharged=True,c17_inputs=[],c02_discharged=True,c02_inputs=[],c04_discharged=True,c04_inputs=[],a01_removed=True,general_regular_local_factoriality_proved=False,c18_inputs=['A04'],c13_inputs=['A04'],c10_inputs=[],c15_inputs=[],c14_inputs=['A04'],a04_statement_unchanged=True,new_standard_inputs=[],source_integrity=checked,owned_build_cache_present_at_start=caches,
        owned_full_clean_build=not any(caches.values()),full_compiler_mathlib_bootstrap=False,commands=[])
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
            execute('all_modules_'+project,[lake,'build',*modules],folder)
            for p in sorted(folder.glob('*.lean')):
                if p.name==project+'.lean':continue
                root_count+=1
                execute(project+'_'+p.stem,[lake,'env','lean',p.name],folder)
        assert module_count==610 and root_count==11,(module_count,root_count)
        old_runs=set((ADDON/'verification_runs').glob('*/RESULT.json'))
        execute('round84_build_and_audits',[sys.executable,str(ADDON/'verify_additions.py'),
            '--project',str(PROJECT)],ROOT)
        new_runs=set((ADDON/'verification_runs').glob('*/RESULT.json'))-old_runs
        if len(new_runs)!=1:raise RuntimeError('Could not identify Round84 verification log')
        inner=new_runs.pop();inner_result=baseline.read(inner)
        if inner_result['state']!='PASSED':raise RuntimeError('Round84 audit failed')
        result['round84_result']=inner.relative_to(ROOT).as_posix()
        result['round84_result_sha256']=baseline.sha(inner)
        result['dependencies_after']=baseline.dependency_check(env)
        if result['dependencies_after']!=result['dependencies']:raise RuntimeError('Dependencies changed')
        if integrity()!=checked:raise RuntimeError('Sources changed')
        result.update(state='PASSED',library_module_count=module_count,root_check_count=root_count,
            classical_input_count=2,allowed_axioms=['propext','Classical.choice','Quot.sound'])
    except Exception as exc:
        result.update(state='FAILED',error=str(exc));raise
    finally:baseline.save(out/'RESULT.json',result)
    print('ROUND84 PUBLICATION VERIFICATION PASSED: '+str(out),flush=True)
    return 0

if __name__=='__main__':raise SystemExit(main())
