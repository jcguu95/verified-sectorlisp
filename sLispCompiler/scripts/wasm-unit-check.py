#!/usr/bin/env python3
"""remote host checks for compiler input, terminals, limits and observable partial effects."""
import json
import subprocess
from pathlib import Path
from wasm_engine import load_engine, run

ROOT = Path(__file__).resolve().parents[1]

def main():
    directory = ROOT/'build/wasm-units'
    directory.mkdir(parents=True,exist_ok=True)
    launcher = [str(ROOT/'scripts/wasm-lean'),'--run','WasmMain.lean']
    units = []
    values = [('nil','NIL','NIL'),('empty','()','NIL'),('quote','(QUOTE T)','T'),
        ('punctuation','(QUOTE (a A 123 . ;))','(a . (A . (123 . (. . (; . NIL)))))'),
        ('dotted','(CONS (QUOTE A) (QUOTE B))','(A . B)'),
        ('anonymous-tag','((WHATEVER (X) X) (QUOTE A))','A'),
        ('duplicate','((LAMBDA (X X) X) (QUOTE A) (QUOTE B))','B'),
        ('extra-argument','((LAMBDA () (QUOTE A)) (QUOTE EXTRA))','A'),
        ('dynamic','(PROGRAM ((F () X)) ((LAMBDA (X) (F)) (QUOTE DYNAMIC)))','DYNAMIC'),
        ('large-quote','(QUOTE ('+' '.join(['A']*200)+'))',None)]
    errors = [('unbound','UNKNOWN','unbound variable'),
        ('cond','(COND)','invalid heap pointer 6656'),
        ('arguments','((LAMBDA (X) X))','insufficient argument list'),
        ('read-eof','(READ)','EOF during READ')]
    fixtures = [dict(name=name,expression=text) for name,text,_ in values+errors]
    fixtures += [dict(name='limits',expression='(CONS (QUOTE A) (QUOTE B))'),
                 dict(name='recursive',expression='(PROGRAM ((F () (F))) (F))'),
                 dict(name='partial-eof',expression='(CONS (READ) (READ))',input='NEW '),
                 dict(name='read-limit',expression='(READ)',input='NEW ')]
    requests = directory/'requests.json'
    requests.write_text(json.dumps(fixtures)+'\n')
    subprocess.run(launcher+['--batch',str(requests),str(directory)],cwd=ROOT,check=True)
    wasmtime = load_engine()
    config = wasmtime.Config()
    config.consume_fuel = True
    config.max_wasm_stack = 16*1024*1024
    engine = wasmtime.Engine(config)
    def execute(name,settings=None):
        metadata = json.loads((directory/(name+'.json')).read_text())
        binary,snapshot = run((directory/(name+'.wat')).read_text(),metadata,settings,
                              want_render=name in {n for n,_,_ in values},engine=engine)
        (directory/(name+'.wasm')).write_bytes(binary)
        return metadata,snapshot
    def check(label,ok):
        assert ok,label
        units.append(label)
        print('PASS Wasm unit',label,flush=True)
    for name,_,value in values:
        metadata,snapshot = execute(name)
        check(name,snapshot['status']=='exit' and (value is None or snapshot['render']==value))
        if name=='large-quote':check('source heap exceeds sector',metadata['initial_count']*4>512)
    for name,_,error in errors:
        metadata,snapshot = execute(name)
        if name == 'cond':
            # The repaired Evcon has no require15 guard. Canonical NIL's raw
            # tail is 76; its clause word 59392 reaches heap index 6656.
            # Keep this exact bounds-error regression, not an arbitrary trap.
            assert metadata['root'] == 32768 and metadata['initial_count'] == 1
            assert metadata['initial_heap'] == [[18,0]]
            assert metadata['atoms'][:4] == [78,73,76,0]
            assert metadata['atoms'][76:80] == [0,232,73,1]
            assert snapshot['steps'] == 4 and snapshot['cx'] == 32772
            assert snapshot['heap'] == [18,0,0,0]
            assert snapshot['finish'] == metadata['finish'] and snapshot['bp'] == 0
            assert snapshot['data'] == metadata['atoms'] + [0]*(4096-metadata['finish'])
            assert snapshot['events'] == [] and snapshot['keys'] == [] and snapshot['output'] == []
        check(name,snapshot['status']==error and snapshot['ax'] is None)
    _,snapshot = execute('limits',dict(fuel=2))
    check('fuel exhausted',snapshot['status']=='evaluation fuel exhausted' and snapshot['steps']==2)
    metadata = json.loads((directory/'limits.json').read_text())
    _,snapshot = execute('limits',dict(heap_limit=metadata['initial_count']))
    check('heap exhausted',snapshot['status']=='heap capacity exhausted')
    _,snapshot = execute('recursive',dict(fuel=200))
    check('recursive fuel exhausted',snapshot['status']=='evaluation fuel exhausted' and snapshot['steps']==200)
    metadata,snapshot = execute('partial-eof')
    check('EOF retains completed intern and ordered output',snapshot['status']=='EOF during READ'
          and snapshot['output']==[78,69,87,32]
          and snapshot['data'][metadata['finish']:metadata['finish']+4]==[78,69,87,0])
    metadata = json.loads((directory/'read-limit.json').read_text())
    _,snapshot = execute('read-limit',dict(atom_limit=metadata['finish']))
    check('READ atom exhausted',snapshot['status']=='atom storage exhausted')
    for index,text in enumerate(['','(',')','(QUOTE A) (QUOTE B)','(QUOTE 雪)','(PROGRAM ((F ())) NIL)']):
        source = directory/'bad.lisp'
        source.write_text(text)
        result = subprocess.run(launcher+[str(source),str(directory/'bad.wat')],cwd=ROOT,capture_output=True,text=True)
        check('malformed source '+str(index),result.returncode==1 and 'compile error:' in result.stderr)
    for label,request in [('wrong JSON type',dict(name='bad',expression='NIL',input=42)),
        ('unsafe name',dict(name='../bad',expression='NIL')),
        ('non-ASCII input',dict(name='bad',expression='(READ)',input='雪')),
        ('invalid rootFn',dict(name='bad',expression='NIL',rootFn=23))]:
        requests.write_text(json.dumps([request])+'\n')
        result = subprocess.run(launcher+['--batch',str(requests),str(directory)],cwd=ROOT,capture_output=True,text=True)
        check(label,result.returncode==1)
    result = subprocess.run(launcher,cwd=ROOT,capture_output=True,text=True)
    check('CLI usage',result.returncode==2 and 'Usage:' in result.stderr)
    source = directory/'example.lisp'
    source.write_text('(CONS (QUOTE A) (QUOTE B))\n')
    output = directory/'example.wat'
    subprocess.run(launcher+[str(source),str(output)],cwd=ROOT,check=True)
    metadata = json.loads(Path(str(output)+'.json').read_text())
    _,snapshot = run(output.read_text(),metadata,want_render=True,engine=engine)
    check('single-file CLI executable metadata',snapshot['render']=='(A . B)')
    (ROOT/'build/wasm-unit-report.json').write_text(json.dumps(dict(status='tested-not-proved',cases=units),indent=2)+'\n')
    print('ALL',len(units),'WASM UNIT/CLI CHECKS PASSED',flush=True)

if __name__=='__main__':main()
