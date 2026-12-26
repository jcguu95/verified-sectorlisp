#!/usr/bin/env python3
"""Validate runtime against sealed source snapshots; NOT compiler acceptance.

This harness builds only a dynamic runtime module from reference initial memory.
The final acceptance harness must instead execute Lean-generated modules.
"""
import hashlib
import json
import re
import struct
import tarfile
from pathlib import Path
from wasm_engine import load_engine, run

ROOT = Path(__file__).resolve().parents[1]
ARCHIVE_SHA = '11866fa08ba1fcf341e4f9b3afca690997b13b6b789a5cc3143b46adcee4cccc'

def contract_strings(name):
    text = (ROOT / 'SlispCompiler/Wasm/Contract.lean').read_text()
    body = text.split('def ' + name + ' : List String :=', 1)[1].split(']', 1)[0]
    return re.findall(r'"([^"]*)"', body)

def segment(offset, data):
    return '(data (i32.const %d) "%s")\n' % (offset, ''.join('\\%02x' % b for b in data))

def reference_module(reference, request):
    metadata = reference['metadata']
    count = (metadata['initial_cx'] - 32768) // 4
    data = bytearray(metadata['initial_cx'])
    for byte in metadata['data']:
        data[byte['offset']] = byte['byte']
    heap = list(struct.iter_unpack('<HH', data[32768:]))
    finish = max(offset + len(name.encode('latin-1')) + 1
                 for offset, name in reference['initial_atoms'])
    mutations = []
    def resolve(path):
        pointer = metadata['source_root']
        for part in path:
            assert part in 'AD'
            pointer = heap[(pointer - 32768) // 4][part == 'D']
        return pointer
    for spec in request.get('mutations') or []:
        path = spec['fieldPath']
        mutations.append(dict(event=spec['event'], cell=(resolve(path[:-1])-32768)//4,
                              cdr=path[-1] == 'D', value=resolve(spec['destPath'])))
    header = '''(module
(type $node_type (func (param i32) (result i32)))
(import "sectorlisp" "read_key" (func $read_key_host (result i32)))
(import "sectorlisp" "write_byte" (func $write_byte (param i32)))
(import "sectorlisp" "event" (func $event (param i32 i32 i32 i32)))
(import "sectorlisp" "hit" (func $hit (param i32)))
(import "sectorlisp" "abort" (func $abort (param i32 i32)))
(memory (export "memory") 2 2048)
(table 0 funcref)
(global $initial_count i32 (i32.const 0))
'''
    globals_ = dict(heap_count=count, finish=finish, fuel=1000000, steps=0,
                    heap_limit=1000000, atom_limit=32768, cache=0, pending=0,
                    scratch=0, static_hits=0, dynamic_hits=0)
    for name, value in globals_.items():
        header += '(global $%s (export "%s") (mut i32) (i32.const %d))\n' % (name,name,value)
    header += segment(0, data[:finish])
    header += segment(32768, b''.join(struct.pack('<I', p) for p in [0,4,12,18,23,28,34,38,42,47,50,471]))
    header += segment(65536, b''.join(struct.pack('<II', *cell) for cell in heap))
    header += '\n'.join((ROOT / 'SlispCompiler/Wasm' / name).read_text()
                         for name in ['runtime-core.wat','runtime-io.wat'])
    header += '\n(func (export "run") (result i32)\n'
    header += '(global.set $scratch (i32.add (i32.const 65536) (i32.mul (global.get $heap_limit) (i32.const 8))))\n'
    header += '(call $eval (i32.const %d) (i32.const 0))))\n' % metadata['source_root']
    runner = dict(input=list((request.get('input') or '').encode('ascii')),
                  mutations=mutations, rules=contract_strings('semanticRules'), errors=contract_strings('errors'))
    return header, runner

def main():
    archive_path = ROOT.parent / 'sLispInterpreter/evidence/split-validation-artifacts.tar.gz'
    assert hashlib.sha256(archive_path.read_bytes()).hexdigest() == ARCHIVE_SHA
    wasmtime = load_engine()
    config = wasmtime.Config()
    config.consume_fuel = True
    config.max_wasm_stack = 16*1024*1024
    engine = wasmtime.Engine(config)
    fields = ['status','ax','cx','bp','heap','data','events','keys','output','finish','steps','rules','render']
    cases, failures, covered = [], [], set()
    with tarfile.open(archive_path) as archive:
        requests = json.load(archive.extractfile('build/source-requests.json'))
        for index, request in enumerate(requests):
            reference = json.load(archive.extractfile('build/source-results/'+request['name']+'.json'))
            wat, metadata = reference_module(reference, request)
            binary, observed = run(wat, metadata, want_render=request.get('result') is not None, engine=engine)
            differences = [field for field in fields if observed[field] != reference['snapshot'][field]]
            covered.update(observed['rules'])
            cases.append(dict(name=request['name'], differences=differences,
                              wasm_sha256=hashlib.sha256(binary).hexdigest()))
            if differences:
                failures.append(dict(name=request['name'], differences={
                    field:dict(expected=reference['snapshot'][field], actual=observed[field])
                    for field in differences}))
                print('FAIL',request['name'],differences,flush=True)
                if len(failures) == 5: break
            elif (index+1)%50 == 0:
                print('PASS runtime',index+1,flush=True)
    report = dict(status='runtime-tested-compiler-pending' if not failures else 'failed',
                  reference_archive_sha256=ARCHIVE_SHA, cases=cases, failures=failures,
                  rules=sorted(covered), compiler_acceptance=False)
    (ROOT/'build').mkdir(exist_ok=True)
    (ROOT/'build/wasm-runtime-report.json').write_text(json.dumps(report,indent=2)+'\n')
    assert not failures, 'runtime differs from sealed source snapshots'
    assert len(cases) == 780
    assert covered == set(contract_strings('semanticRules'))
    print('PASS 780 runtime observations and 40 rules; Lean compiler acceptance pending')

if __name__ == '__main__': main()
