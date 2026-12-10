#!/usr/bin/env python3
"""remote-only seeded differential tests against unchanged Sector Lisp in Unicorn."""
import hashlib,json,random,shutil,subprocess
from pathlib import Path
from native_oracle import execute,unicorn

root=Path(__file__).resolve().parents[1]
seed=80861210
rng=random.Random(seed)
atoms=['NIL','T','A','B','C','a','b','1','12','123']
def datum(depth=2):
    if depth==0 or rng.random()<.65:return rng.choice(atoms)
    return '('+' '.join(datum(depth-1) for _ in range(rng.randrange(4)))+')'
def expression(depth,variables=()):
    if depth==0:
        if variables and rng.random()<.3:return rng.choice(variables)
        return '(QUOTE '+datum()+')' if rng.random()<.85 else '(READ)'
    kind=rng.randrange(10)
    def child():return expression(depth-1,variables)
    if kind<2:return child()
    if kind==2:return '(CONS '+child()+' '+child()+')'
    if kind==3:return '(ATOM '+child()+')'
    if kind==4:return '(EQ '+child()+' '+child()+')'
    if kind==5:return '('+rng.choice(['CAR','CDR'])+' (CONS '+child()+' '+child()+'))'
    if kind==6:return '(COND ('+child()+' '+child()+') ((QUOTE T) '+child()+'))'
    if kind==7:
        name='X'+str(depth)
        return '((LAMBDA ('+name+') '+expression(depth-1,variables+(name,))+') '+child()+')'
    if kind==8:return '(PRINT '+child()+')'
    return '((LAMBDA (F'+str(depth)+') (F'+str(depth)+' '+child()+')) (QUOTE (LAMBDA (Y) Y)))'

cases=[]
def add(text,input_text='',result=None):
    cases.append({'name':f'case-{len(cases):04d}','expression':text,'input':input_text,'result':result})
for length in range(17):
    value='('+' '.join('A' for _ in range(length))+')'
    add('(PROGRAM ((F (X) (COND ((ATOM X) (QUOTE DONE)) ((QUOTE T) (F (CDR X)))))) (F (QUOTE '+value+')))','', 'DONE')
    add('(PROGRAM ((F (X) (COND ((ATOM X) (QUOTE EVEN)) ((QUOTE T) (G (CDR X))))) (G (X) (COND ((ATOM X) (QUOTE ODD)) ((QUOTE T) (F (CDR X)))))) (F (QUOTE '+value+')))','', 'EVEN' if length%2==0 else 'ODD')
for _ in range(50):
    value=datum(3)
    add('((LAMBDA (X) ((LAMBDA (F) (F)) (QUOTE (LAMBDA () X)))) (QUOTE '+value+'))')
    add('((LAMBDA (F) (F (QUOTE '+value+'))) (CONS (QUOTE LAMBDA) (CONS (QUOTE (X)) (CONS (QUOTE X) NIL))))')
    add('(PROGRAM ((F (X) (CONS X X)) (G (Y) (EQ (CAR Y) (CDR Y)))) (G (F (CONS (QUOTE '+value+') NIL))))','', 'NIL')
    add('((LAMBDA (X X) X) (QUOTE '+value+') (QUOTE LAST))','', 'LAST')
for _ in range(400):add(expression(rng.randrange(2,5)), 'A (B C) NIL a 123 '*100)
add('((LAMBDA (F) (F (QUOTE (A B)))) (READ))','(LAMBDA (X) (CAR X)) ', 'A')
add('(EQ (READ) (READ))','SAME SAME ', 'T')

directory=root/'build/fuzz-oracles'
shutil.rmtree(directory,ignore_errors=True);directory.mkdir(parents=True)
corpus=root/'build/fuzz-cases.json';corpus.write_text(json.dumps(cases,indent=2)+'\n')
subprocess.run(['/usr/bin/python3.9',str(root/'scripts/build.py'),'--check-only','--compiler-only'],cwd=root,check=True)
subprocess.run([str(root/'scripts/lean'),'--run','FuzzExport.lean',str(corpus),str(directory)],cwd=root,check=True)
rows=[]
report_path=root/'build/fuzz-emulator-report.json'
def save(failure=None):
    report={'status':'failed' if failure else 'tested-not-proved','seed':seed,'emulator':'Unicorn '+unicorn.__version__,
        'total_cases':len(cases),'passing_cases':len(rows),'cases':rows,'failure':failure,
        'source_sha256':{name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in
            ['FuzzExport.lean','SlispCompiler/FullCompiler.lean','scripts/fuzz-emulator.py','scripts/native_oracle.py']}}
    report_path.write_text(json.dumps(report,indent=2)+'\n')
for case in cases:
    path=directory/(case['name']+'.bin');code=path.read_bytes()
    meta=json.loads(Path(str(path)+'.json').read_text())
    try:
        source=execute(meta,code,True,case)
        native=execute(meta,code,False,case)
        for field in ['ax','cx','bp','heap','data','events','keys','output']:
            assert native[field]==source[field],('native/original mismatch',field)
        if case['result'] is not None:
            for result in [native,source]:assert result['render']==case['result'],('golden result',result['render'],case['result'])
    except Exception as error:
        save({'case':case,'error':repr(error)})
        print('FAIL FUZZ '+case['name']+': '+case['expression']+'; '+repr(error),flush=True)
        raise
    rows.append({'name':case['name'],'native_instructions':native['instructions'],
        'original_instructions':source['instructions'],'code_sha256':hashlib.sha256(code).hexdigest(),
        'raw_AX':native['ax'],'heap_sha256':hashlib.sha256(native['heap']).hexdigest()})
    if len(rows)%50==0:print(f'PASS independent seeded x86 {len(rows)}/{len(cases)}',flush=True)
save()
print(f'ALL {len(rows)} SEEDED CURRENT-COMPILER UNICORN CASES PASSED; seed={seed}; tested, not proved',flush=True)
