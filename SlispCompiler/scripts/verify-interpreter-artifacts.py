#!/usr/bin/env python3
"""Local data verification of downloaded remote host evidence; performs no Lean compute."""
import argparse,hashlib,json,subprocess,tarfile
from pathlib import Path

parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive',type=Path)
parser.add_argument('--sha256',required=True,help='SHA-256 observed on remote host before download')
parser.add_argument('--receipt',required=True,type=Path)
parser.add_argument('--output',required=True,type=Path)
args=parser.parse_args()
root=Path(__file__).resolve().parents[1]
sha=lambda data:hashlib.sha256(data).hexdigest()
assert sha(args.archive.read_bytes())==args.sha256,'downloaded archive hash mismatch'
receipt=json.loads(args.receipt.read_text())
assert receipt['state']=='succeeded' and receipt['exit_code']==0,'remote host job did not succeed'
with tarfile.open(args.archive,'r:gz') as archive:
    def read(name):
        file=archive.extractfile(name)
        assert file is not None,('missing artifact',name)
        return file.read()
    def load(name):return json.loads(read('build/'+name))
    report=load('interpreter-check-report.json')
    baseline=load('emulator-check-report.json')
    native=load('full-native-oracle-report.json')
    fuzz=load('fuzz-emulator-report.json')
    corpus=load('fuzz-cases.json')
    for result in [report,baseline,native,fuzz]:assert result['status']=='tested-not-proved'
    expected=dict(full=128,fuzz=636,capacity=5,raw=7)
    counts={group:sum(row['group']==group for row in report['cases']) for group in expected}
    assert counts==expected and report['passing_cases']==len(report['cases'])
    assert report['loader_execution_checks']==11 and report['public_cli_checks']==2
    assert report['compiler_model_checks']==baseline['full_model_checks']==256
    assert baseline['independent_cases']==128 and baseline['capacity_cases']==5
    assert len(native['cases'])==128 and len(native['capacities'])==5
    assert fuzz['passing_cases']==fuzz['total_cases']==len(corpus)==636
    assert len({(case['expression'],case['input']) for case in corpus})==report['distinct_fuzz_inputs']==502
    assert sha(read('build/interpreter-unit-output.txt'))==report['unit_output_sha256']
    assert sum(line.startswith('PASS interpreter ') for line in read('build/interpreter-unit-output.txt').decode().splitlines())==11
    assert len({row['name'] for row in report['cases']})==len(report['cases'])
    for row in report['cases']:
        binary=read(row['artifact']);metadata=read(row['artifact']+'.json')
        snapshot=read('build/interpreter-results/'+row['name']+'.json')
        assert sha(binary)==row['binary_sha256'] and sha(metadata)==row['metadata_sha256']
        assert sha(snapshot)==row['snapshot_sha256']
        state=json.loads(snapshot)
        assert state['status']==row['status'] and state['code_preserved']
    for name,digest in report['source_sha256'].items():
        assert sha((root/name).read_bytes())==digest,('current source differs',name)
        historical=subprocess.check_output(['git','show',receipt['repo_head']+':'+name],cwd=root)
        assert sha(historical)==digest,('receipt revision differs',name)
    assert receipt['source_sha256']==report['source_sha256']['scripts/build.py']
    pins=json.loads((root/'model-pins.json').read_text())
    for module,digest in pins['sha256'].items():
        assert sha(root.joinpath(*module.split('.')).with_suffix('.lean').read_bytes())==digest
    result=dict(status='tested-not-proved',archive_sha256=args.sha256,od_job=receipt['job_id'],
        tested_revision=receipt['repo_head'],emulator=report['emulator'],groups=counts,
        distinct_generated_inputs=502,loader_execution_checks=11,public_cli_checks=2,
        compiler_model_checks=256,snapshots_verified=len(report['cases']),
        source_hashes_verified=len(report['source_sha256']),model_hashes_verified=len(pins['sha256']),
        interpreter_report_sha256=sha(read('build/interpreter-check-report.json')),
        baseline_report_sha256=sha(read('build/emulator-check-report.json')),
        native_report_sha256=sha(read('build/full-native-oracle-report.json')),
        fuzz_report_sha256=sha(read('build/fuzz-emulator-report.json')),
        formal_proof_complete=False,full_8086_isa_complete=False,boot_repl_complete=False)
args.output.write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
