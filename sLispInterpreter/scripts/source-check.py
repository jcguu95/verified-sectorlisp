#!/usr/bin/env python3
"""remote-only direct source interpreter vs original Sector Lisp in Unicorn.
No compiler artifact or Lean CPU simulator prepares or executes the source.
The pinned original binary is used solely as an independent test oracle.
"""
import hashlib,json,runpy,shutil,subprocess,tarfile
from pathlib import Path
from native_oracle import execute,unicorn,binary
root=Path(__file__).resolve().parents[1]
git_root=Path(subprocess.check_output(['git','rev-parse','--show-toplevel'],cwd=root,text=True).strip())
git_prefix=root.relative_to(git_root).as_posix()
pins=json.loads((root/'model-pins.json').read_text())
for module,digest in pins['sha256'].items():
    assert hashlib.sha256(root.joinpath(*module.split('.')).with_suffix('.lean').read_bytes()).hexdigest()==digest,('modified model',module)
def command(*args):
    subprocess.run(list(map(str,args)),cwd=root,check=True)
command('/usr/bin/python3.9',root/'scripts/build.py','--check-only','--source-build-only')
(root/'build').mkdir(exist_ok=True)
units=subprocess.run([str(root/'scripts/lean'),'--run','SourceTests.lean'],cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(units.stdout,flush=True)
(root/'build/source-unit-output.txt').write_text(units.stdout)
units.check_returncode()
unit_count=sum(line.startswith('PASS source unit ') for line in units.stdout.splitlines())
assert unit_count>=30,unit_count
cases,groups,original=runpy.run_path(str(root/'scripts/source-corpus.py'))['corpus']()
requests=root/'build/source-requests.json';requests.write_text(json.dumps(cases,indent=2)+'\n')
directory=root/'build/source-results';shutil.rmtree(directory,ignore_errors=True)
command(root/'scripts/lean','--run','SourceMain.lean','--batch',requests,directory)
rows=[];coverage={};report_path=root/'build/source-interpreter-report.json'
source_paths=['scripts/sync-run.py','SlispInterpreter.lean','SourceMain.lean','SourceTests.lean','SlispInterpreter/Core.lean',
    'SlispInterpreter/Parser.lean','SlispInterpreter/API.lean','SlispInterpreter/Interactive.lean',
    'scripts/build.py','scripts/source-check.py','scripts/source-corpus.py',
    'scripts/source-fuzz.py','scripts/source-main-tests.py','scripts/native_oracle.py',
    'tests/source-coverage.json','tests/bios-fixtures.json','tests/full-fixtures.json','model-pins.json','lakefile.toml','lean-toolchain']
def save(failure=None):
    report={'status':'failed' if failure else 'tested-not-proved','failure':failure,
        'emulator':'Unicorn '+unicorn.__version__,'oracle':'pinned original Sector Lisp, NOT compiler output',
        'official_binary_sha256':hashlib.sha256(binary).hexdigest(),'seed':80861210,
        'git_prefix':git_prefix,'total_cases':len(cases),'passing_cases':len(rows),'unit_cases':unit_count,
        'groups':{g:sum(row['group']==g for row in rows) for g in ['full','fuzz','boundary']},
        'distinct_generated':len({(c['expression'],c.get('input','')) for c in cases if groups[c['name']]=='fuzz'}),
        'semantic_rule_hits':coverage,'cases':rows,
        'source_sha256':{p:hashlib.sha256((root/p).read_bytes()).hexdigest() for p in source_paths}}
    report_path.write_text(json.dumps(report,indent=2)+'\n')
for case in cases:
    name=case['name']; path=directory/(name+'.json');lean=json.loads(path.read_text());snap=lean['snapshot']
    try:
        assert snap['status']=='exit',('source terminal',snap['status'])
        oracle=execute(lean['metadata'],b'',True,case)
        for field in ['ax','cx','bp','heap','data','events','keys','output']:
            expected=oracle[field]
            if field in ['heap','data']:expected=list(expected)
            if field=='events':expected=[list(e)+([0] if e[0]=='keyboard' else []) for e in expected]
            assert snap[field]==expected,(field,'source',snap[field] if field not in ['heap','data','events'] else 'see snapshot',
                'original',expected if field not in ['heap','data','events'] else 'see oracle')
        if groups[name]=='full':assert snap['output']==case.get('output',[]),('golden output',snap['output'])
        if case.get('rawAX') is not None:assert snap['ax']==case['rawAX'],('golden raw AX',snap['ax'])
        if case.get('result') is not None:
            assert snap['render']==case['result'],('golden source value',snap['render'],case['result'])
            assert oracle['render']==case['result'],('golden original value',oracle['render'],case['result'])
        for rule in snap['rules']:coverage.setdefault(rule,[]).append(name)
        rows.append(dict(name=name,original_name=original[name],group=groups[name],raw_AX=snap['ax'],steps=snap['steps'],
            original_instructions=oracle['instructions'],snapshot_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
            heap_sha256=hashlib.sha256(bytes(snap['heap'])).hexdigest()))
        if len(rows)%50==0:print(f'PASS direct Lisp/original {len(rows)}/{len(cases)}',flush=True)
    except Exception as e:
        save(dict(case=case,error=repr(e)));raise
inventory=json.loads((root/'tests/source-coverage.json').read_text())
missing=set(inventory['required_hits'])-coverage.keys()
if missing:save({'missing_semantic_rules':sorted(missing)});raise AssertionError(('unexercised rules',missing))
assert {row['group'] for row in rows}=={'full','fuzz','boundary'} and len(rows)==780
command('/usr/bin/python3.9',root/'scripts/source-main-tests.py')
cli_report=json.loads((root/'build/source-main-report.json').read_text())
assert cli_report['status']=='tested-not-proved'
save()
with tarfile.open(root/'build/source-validation-artifacts.tar.gz','w:gz') as archive:
    for path in ['build/source-requests.json','build/source-results','build/source-unit-output.txt',
        'build/source-interpreter-report.json','build/source-main-report.json']:
        archive.add(root/path,arcname=path)
print(f'ALL DIRECT SECTOR LISP CHECKS PASSED: 128 full, 636 generated (502 distinct), 16 reader boundaries, {unit_count} units, {len(coverage)} semantic branches, {len(cli_report["cases"])} CLI/interactive; tested-not-proved',flush=True)
