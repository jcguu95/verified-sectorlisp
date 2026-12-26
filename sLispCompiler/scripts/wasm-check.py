#!/usr/bin/env python3
"""remote host acceptance of actual Lean-generated Wasm, source snapshots and original ISA oracle."""
import hashlib
import json
import os
import struct
import subprocess
import tarfile
from pathlib import Path
from wasm_engine import load_engine, run

ROOT = Path(__file__).resolve().parents[1]
REFERENCE_SHA = '11866fa08ba1fcf341e4f9b3afca690997b13b6b789a5cc3143b46adcee4cccc'

def main():
    os.chdir(ROOT)
    reference_path = ROOT/'build/wasm-reference.tar.gz'
    assert hashlib.sha256(reference_path.read_bytes()).hexdigest() == REFERENCE_SHA
    from native_oracle import execute, unicorn, binary as original_binary
    wasmtime = load_engine()
    config = wasmtime.Config()
    config.consume_fuel = True
    config.max_wasm_stack = 16*1024*1024
    engine = wasmtime.Engine(config)
    directory = ROOT/'build/wasm-results'
    directory.mkdir(exist_ok=True)
    rows, covered, failures = [], set(), []
    source_fields = ['status','ax','cx','bp','heap','data','events','keys','output','finish','steps','rules','render']
    oracle_fields = ['ax','cx','bp','heap','data','events','keys','output','render']
    report_path = ROOT/'build/wasm-report.json'
    def save():
        report = dict(status='failed' if failures else 'tested-not-proved', cases=rows,
                      failures=failures, source_reference_archive_sha256=REFERENCE_SHA,
                      source_reference='sealed remote host Lean interpreter snapshots',
                      engine='Wasmtime 39.0.0', oracle='original Sector Lisp in Unicorn '+unicorn.__version__,
                      original_binary_sha256=hashlib.sha256(original_binary).hexdigest(),
                      semantic_rules=sorted(covered), formal_correctness_proof=False,
                      compiler_source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                          for p in sorted((ROOT/'SlispCompiler/Wasm').glob('*')) if p.is_file()})
        report_path.write_text(json.dumps(report,indent=2)+'\n')
    with tarfile.open(reference_path) as archive:
        requests = json.load(archive.extractfile('build/source-requests.json'))
        requests_path = ROOT/'build/wasm-requests.json'
        requests_path.write_text(json.dumps(requests,indent=2)+'\n')
        subprocess.run([str(ROOT/'scripts/wasm-lean'),'--run','WasmMain.lean','--batch',
                        str(requests_path),str(directory)],check=True)
        for request in requests:
            name = request['name']
            reference = json.load(archive.extractfile('build/source-results/'+name+'.json'))
            metadata_path = directory/(name+'.json')
            wat_path = directory/(name+'.wat')
            metadata = json.loads(metadata_path.read_text())
            try:
                initial = bytearray(reference['metadata']['initial_cx'])
                for byte in reference['metadata']['data']: initial[byte['offset']] = byte['byte']
                reference_heap = [list(cell) for cell in struct.iter_unpack('<HH',initial[32768:])]
                assert metadata['root'] == reference['metadata']['source_root'], 'initial root differs'
                assert metadata['initial_heap'] == reference_heap, 'initial source heap differs'
                assert metadata['atoms'] == list(initial[:metadata['finish']]), 'initial atom bytes differ'
                binary, snapshot = run(wat_path.read_text(),metadata,
                                       want_render=request.get('result') is not None, engine=engine)
                wat_path.with_suffix('.wasm').write_bytes(binary)
                snapshot_path = directory/(name+'.snapshot.json')
                snapshot_path.write_text(json.dumps(snapshot,indent=2)+'\n')
                for field in source_fields:
                    assert snapshot[field] == reference['snapshot'][field], ('Lean interpreter',field)
                oracle_metadata = dict(reference['metadata'],code_start=0)
                oracle = execute(oracle_metadata,b'',True,request)
                for field in oracle_fields:
                    expected = oracle[field]
                    if field in ('heap','data'): expected = list(expected)
                    if field == 'events': expected = [list(e)+([0] if e[0]=='keyboard' else []) for e in expected]
                    assert snapshot[field] == expected, ('original Sector Lisp',field)
                if request.get('result') is not None: assert snapshot['render'] == request['result'], 'golden value'
                if request.get('rawAX') is not None: assert snapshot['ax'] == request['rawAX'], 'golden raw value'
                if name.startswith('full-'): assert snapshot['output'] == request.get('output',[]), 'golden output'
                covered.update(snapshot['rules'])
                rows.append(dict(name=name, wasm_sha256=hashlib.sha256(binary).hexdigest(),
                                 wat_sha256=hashlib.sha256(wat_path.read_bytes()).hexdigest(),
                                 metadata_sha256=hashlib.sha256(metadata_path.read_bytes()).hexdigest(),
                                 snapshot_sha256=hashlib.sha256(snapshot_path.read_bytes()).hexdigest(),
                                 static_hits=snapshot['static_hits'],dynamic_hits=snapshot['dynamic_hits'],
                                 original_instructions=oracle['instructions']))
                if len(rows)%50 == 0: print('PASS compiled Wasm/source/original',len(rows),flush=True)
            except Exception as error:
                failures.append(dict(name=name,error=repr(error)))
                save()
                raise
    assert len(rows) == 780
    assert len(covered) == 40
    assert sum(row['static_hits'] for row in rows) > 0, 'compiled source entries never executed'
    assert sum(row['dynamic_hits'] for row in rows) > 0, 'dynamic function execution untested'
    save()
    print('PASS 780 Lean-compiled Wasm programs/source/original, 40 semantic branches; no proof claimed')

if __name__ == '__main__': main()
