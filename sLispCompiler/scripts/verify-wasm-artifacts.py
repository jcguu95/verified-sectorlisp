#!/usr/bin/env python3
"""Check retained evidence hashes and its actual committed package export. No Lean execution."""
import argparse
import hashlib
import io
import json
import re
import subprocess
import tarfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
def digest(data):return hashlib.sha256(data).hexdigest()

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('archive',type=Path)
    parser.add_argument('--sha256',required=True)
    parser.add_argument('--receipt',type=Path,required=True)
    parser.add_argument('--export',dest='export_path',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    arguments = parser.parse_args()
    assert digest(arguments.archive.read_bytes())==arguments.sha256,'archive hash mismatch'
    receipt = json.loads(arguments.receipt.read_text())
    export = json.loads(arguments.export_path.read_text())
    assert receipt['state']=='succeeded' and receipt['exit_code']==0
    assert receipt['repo_head']==export['export']
    assert receipt['session']==export['session'] and receipt['job_id']==export['job']
    tree = subprocess.check_output(['git','rev-parse',export['canonical']+':sLispCompiler'],cwd=ROOT,text=True).strip()
    assert tree==export['tree']
    committed = subprocess.check_output(['git','archive',export['canonical'],'sLispCompiler'],cwd=ROOT.parent)
    with tarfile.open(fileobj=io.BytesIO(committed)) as sources:
        source_bytes = {member.name.removeprefix('sLispCompiler/'):sources.extractfile(member).read()
                        for member in sources if member.isfile()}
    def source(path):return source_bytes[path]
    with tarfile.open(arguments.archive) as archive:
        names = archive.getnames()
        assert len(names)==len(set(names)),'duplicate archive member'
        assert all(not Path(name).is_absolute() and '..' not in Path(name).parts for name in names)
        def read(name):return archive.extractfile(name).read()
        report = json.loads(read('build/wasm-report.json'))
        units = json.loads(read('build/wasm-unit-report.json'))
        build = json.loads(read('build/wasm-build-report.json'))
        manifest = json.loads(read('build/wasm-manifest.json'))
        requests = json.loads(read('build/wasm-requests.json'))
        reference_path = ROOT.parent/'sLispInterpreter/evidence/split-validation-artifacts.tar.gz'
        assert digest(reference_path.read_bytes())==report['source_reference_archive_sha256']
        with tarfile.open(reference_path) as reference:
            assert requests==json.load(reference.extractfile('build/source-requests.json'))
        assert report['status']==units['status']=='tested-not-proved'
        assert report['failures']==[] and report['formal_correctness_proof'] is False
        assert report['engine']=='Wasmtime 39.0.0'
        assert report['original_binary_sha256']=='0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953'
        assert report['source_reference_archive_sha256']=='a6224aa6f8d053ceca72b9cd613e81b915f56264ba01cafd63c0c87d58fb6b71'
        expected = {r['name'] for r in requests}
        rows = report['cases']
        assert len(expected)==len(requests)==len(rows)==780
        assert {row['name'] for row in rows}==expected
        assert len(report['semantic_rules'])==40
        rule_text = source('SlispCompiler/Wasm/Contract.lean').decode().split('def semanticRules : List String :=',1)[1].split(']',1)[0]
        assert set(report['semantic_rules'])==set(re.findall(r'"([^"]*)"',rule_text))
        assert sum(row['static_hits'] for row in rows)>0 and sum(row['dynamic_hits'] for row in rows)>0
        assert len(units['cases'])>=30 and len(units['cases'])==len(set(units['cases']))
        assert build['status']=='compiled-not-tested' and build['toolchain']=='leanprover/lean4:v4.35.0-rc3'
        for inventory in [build['source_sha256'],manifest['source_sha256'],report['compiler_source_sha256']]:
            for path,sha in inventory.items():assert digest(source(path))==sha,('source hash mismatch',path)
        assert digest(source('scripts/wasm-job.py'))==receipt['source_sha256']
        for row in rows:
            prefix = 'build/wasm-results/'+row['name']
            for extension,field in [('.wat','wat_sha256'),('.wasm','wasm_sha256'),
                                    ('.json','metadata_sha256'),('.snapshot.json','snapshot_sha256')]:
                assert digest(read(prefix+extension))==row[field],(row['name'],field)
            assert read(prefix+'.wasm')[:8]==b'\0asm\x01\0\0\0'
        output = dict(status='verified-finite-tests-not-proved',canonical=export['canonical'],
                      package_tree=tree,job=export['job'],archive_sha256=arguments.sha256,
                      programs=len(rows),semantic_rules=40,units=len(units['cases']),
                      compiled_source_entries=sum(row['static_hits'] for row in rows),
                      dynamic_entries=sum(row['dynamic_hits'] for row in rows))
        arguments.output.write_text(json.dumps(output,indent=2)+'\n')
        print(json.dumps(output,indent=2))

if __name__=='__main__':main()
