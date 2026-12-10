#!/usr/bin/env python3
"""Local data verification of remote host evidence; performs no Lean compute."""
import argparse,hashlib,json,runpy,subprocess,tarfile
from pathlib import Path
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive',type=Path)
parser.add_argument('--sha256',required=True)
parser.add_argument('--receipt',type=Path,required=True)
parser.add_argument('--output',type=Path,required=True)
args=parser.parse_args();root=Path(__file__).resolve().parents[1]
sha=lambda b:hashlib.sha256(b).hexdigest()
assert sha(args.archive.read_bytes())==args.sha256,'downloaded archive hash mismatch'
receipt=json.loads(args.receipt.read_text())
assert receipt['state']=='succeeded' and receipt['exit_code']==0,'remote host computation did not succeed'
with tarfile.open(args.archive,'r:gz') as archive:
    def read(name):
        member=archive.extractfile('build/'+name)
        assert member is not None,('missing artifact',name)
        return member.read()
    report=json.loads(read('source-interpreter-report.json'))
    cli=json.loads(read('source-main-report.json'))
    requests=json.loads(read('source-requests.json'))
    assert requests==runpy.run_path(str(root/'scripts/source-corpus.py'))['corpus']()[0],'current source corpus differs from tested requests'
    assert report['status']==cli['status']=='tested-not-proved' and report['failure'] is None
    assert report['passing_cases']==report['total_cases']==len(report['cases'])==len(requests)==780
    assert report['groups']==dict(full=128,fuzz=636,boundary=16)
    assert report['distinct_generated']==len({(r['expression'],r.get('input','')) for r in requests if r['name'].startswith('fuzz-')})==502
    assert sum(line.startswith('PASS source unit ') for line in read('source-unit-output.txt').decode().splitlines())==report['unit_cases']>=30
    assert len({r['name'] for r in report['cases']})==780
    assert {r['name'] for r in requests}=={r['name'] for r in report['cases']}
    observed={}
    for row in report['cases']:
        raw=read('source-results/'+row['name']+'.json');assert sha(raw)==row['snapshot_sha256']
        snap=json.loads(raw)['snapshot'];assert snap['status']=='exit' and snap['ax']==row['raw_AX']
        assert sha(bytes(snap['heap']))==row['heap_sha256']
        for rule in snap['rules']:observed.setdefault(rule,[]).append(row['name'])
    assert observed==report['semantic_rule_hits']
    required=json.loads((root/'tests/source-coverage.json').read_text())['required_hits']
    assert set(required)<=observed.keys()
    assert all(case['status']=='passed' for case in cli['cases']) and len(cli['cases'])>=22
    for name,digest in {**report['source_sha256'],**cli['source_sha256']}.items():
        assert sha((root/name).read_bytes())==digest,('current source differs',name)
        historical=subprocess.check_output(['git','show',receipt['repo_head']+':'+(report.get('git_prefix','').strip('/')+'/' if report.get('git_prefix') not in (None,'','.') else '')+name],cwd=root)
        assert sha(historical)==digest,('receipt revision differs',name)
    assert receipt['source_sha256']==report['source_sha256']['scripts/build.py']
    pins=json.loads((root/'model-pins.json').read_text())
    for module,digest in pins['sha256'].items():
        assert sha(root.joinpath(*module.split('.')).with_suffix('.lean').read_bytes())==digest
    result=dict(status='tested-not-proved',od_job=receipt['job_id'],tested_revision=receipt['repo_head'],
        archive_sha256=args.sha256,emulator=report['emulator'],groups=report['groups'],
        distinct_generated=502,unit_cases=report['unit_cases'],cli_cases=len(cli['cases']),
        semantic_branches=len(observed),snapshots_verified=780,source_hashes_verified=len(report['source_sha256']),
        model_hashes_verified=len(pins['sha256']),formal_proof_complete=False,
        direct_interpreter=True,compiler_or_lean_cpu_in_runtime=False,
        interpreter_report_sha256=sha(read('source-interpreter-report.json')),
        main_report_sha256=sha(read('source-main-report.json')))
args.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
