#!/usr/bin/env python3
"""Verify collected compiler evidence locally; performs no Lean compute."""
import argparse
import hashlib
import json
import subprocess
import tarfile
from pathlib import Path

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument('archive', type=Path)
parser.add_argument('--sha256', required=True)
parser.add_argument('--baseline-receipt', type=Path, required=True)
parser.add_argument('--fuzz-receipt', type=Path, required=True)
parser.add_argument('--output', type=Path, required=True)
args = parser.parse_args()
root = Path(__file__).resolve().parents[1]
sha = lambda data: hashlib.sha256(data).hexdigest()
assert sha(args.archive.read_bytes()) == args.sha256, 'archive hash mismatch'
receipts = [json.loads(p.read_text()) for p in
            [args.baseline_receipt, args.fuzz_receipt]]

def git(*arguments):
    return subprocess.check_output(['git', *arguments], cwd=root)

exports = []
for receipt in receipts:
    assert receipt['state'] == 'succeeded' and receipt['exit_code'] == 0
    revision = receipt['repo_head']
    message = git('show', '-s', '--format=%B', revision).decode().splitlines()
    assert message[0].startswith('remote host package export from ')
    canonical = message[0].removeprefix('remote host package export from ')
    package = next(line.removeprefix('Package: ') for line in message
                   if line.startswith('Package: '))
    recorded_tree = next(line.removeprefix('Tree: ') for line in message
                         if line.startswith('Tree: '))
    assert package == 'sLispCompiler'
    assert git('rev-parse', canonical + ':' + package).decode().strip() == recorded_tree
    assert git('rev-parse', revision + '^{tree}').decode().strip() == recorded_tree
    assert receipt['source_sha256'] == sha(git('show', revision + ':scripts/build.py'))
    for name in ['scripts/build.py', 'scripts/lean', 'scripts/sync-run.py',
                 'lean-toolchain', 'lakefile.toml']:
        assert sha((root / name).read_bytes()) == sha(git('show', revision + ':' + name)), name
    exports.append(dict(job=receipt['job_id'], canonical_revision=canonical,
                        package_tree=recorded_tree, exported_revision=revision))

with tarfile.open(args.archive, 'r:gz') as archive:
    def read(name):
        member = archive.extractfile('build/' + name)
        assert member is not None, name
        return member.read()

    baseline = json.loads(read('emulator-check-report.json'))
    oracle = json.loads(read('full-native-oracle-report.json'))
    fuzz = json.loads(read('fuzz-emulator-report.json'))
    corpus = json.loads(read('fuzz-cases.json'))
    assert baseline['status'] == oracle['status'] == fuzz['status'] == 'tested-not-proved'
    assert baseline['emulator'] == oracle['emulator'] == fuzz['emulator'] == 'Unicorn 2.1.4'
    assert baseline['full_model_checks'] == 256
    assert baseline['independent_cases'] == len(oracle['cases']) == 128
    assert baseline['capacity_cases'] == len(oracle['capacities']) == 5
    assert baseline['oracle_report_sha256'] == sha(read('full-native-oracle-report.json'))
    assert baseline['official_binary_sha256'] == sha((root / 'upstream/sectorlisp.bin').read_bytes())
    assert fuzz['failure'] is None and fuzz['seed'] == 80861210
    assert fuzz['total_cases'] == fuzz['passing_cases'] == len(fuzz['cases']) == len(corpus) == 636
    assert len({(case['expression'], case['input']) for case in corpus}) == 502
    assert sum(case['result'] is not None for case in corpus) == 136
    assert {case['name'] for case in corpus} == {case['name'] for case in fuzz['cases']}
    assert len({case['case'] for case in oracle['cases']}) == 128
    assert len({case['name'] for case in fuzz['cases']}) == 636
    for report, receipt in zip([baseline, fuzz], receipts):
        for name, digest in report['source_sha256'].items():
            assert sha((root / name).read_bytes()) == digest, ('current source', name)
            assert sha(git('show', receipt['repo_head'] + ':' + name)) == digest, ('tested source', name)
    for case in oracle['cases']:
        assert sha(read('full-oracles/' + case['case'])) == case['code_sha256']
    for case in fuzz['cases']:
        assert sha(read('fuzz-oracles/' + case['name'] + '.bin')) == case['code_sha256']
    for case in oracle['capacities']:
        assert read('full-errors/' + case['case'])
    model_checks = sum(line.startswith('PASS full native/original')
                       for index in range(4)
                       for line in read('emulator-model-output-' + str(index) + '.txt').decode().splitlines())
    assert model_checks == 256

pins = json.loads((root / 'model-pins.json').read_text())
for module, digest in pins['sha256'].items():
    assert sha(root.joinpath(*module.split('.')).with_suffix('.lean').read_bytes()) == digest, module
result = dict(status='tested-not-proved', emulator='Unicorn 2.1.4',
              archive_sha256=args.sha256, exports=exports, baseline_cases=128,
              model_checks=256, capacity_cases=5, generated_cases=636,
              unique_generated_source_inputs=502, golden_generated_cases=136,
              seed=80861210, verified_machine_code_files=764,
              verified_dependency_modules=len(pins['sha256']),
              compiler_discrepancies_found=0, correctness_proof_complete=False)
args.output.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps(result, indent=2))
