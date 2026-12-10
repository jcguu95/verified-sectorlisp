#!/usr/bin/env python3
"""remote host only: actual direct-interpreter main, shared stdin and live output."""
import hashlib,json,os,select,subprocess,time
from pathlib import Path
root=Path(__file__).resolve().parents[1]
launcher=[str(root/'scripts/lean'),'--run','SourceMain.lean']
cases=[
 ('EOF','', 'slisp> \n',None),
 ('multiple-rounds','(QUOTE A)\n(QUOTE B)\n','slisp> => A\nslisp> => B\nslisp> \n',None),
 ('multiline','(CONS\n(QUOTE A)\n(QUOTE B))\n','slisp> ... ... => (A . B)\nslisp> \n',None),
 ('blank-lines','\n\nNIL\n','slisp> => NIL\nslisp> \n',None),
 ('parse-error-recovery',')\n(QUOTE RECOVER)\n','slisp> slisp> => RECOVER\nslisp> \n','input error:'),
 ('eval-error-recovery','UNKNOWN\n(QUOTE RECOVER)\n','slisp> slisp> => RECOVER\nslisp> \n','evaluation error: unbound variable'),
 ('READ-PRINT-input-ownership','(PRINT (READ))\nA\n(QUOTE NEXT)\n','slisp> A\nA=> NIL\nslisp> => NEXT\nslisp> \n',None),
 ('READ-name-next-round','(READ)\nRUNTIME\n(QUOTE RUNTIME)\n','slisp> RUNTIME\n=> RUNTIME\nslisp> => RUNTIME\nslisp> \n',None),
 ('READ-EOF','(READ)\n','slisp> slisp> \n','evaluation error: EOF during READ'),
 ('incomplete-EOF','(CONS\n','slisp> ... ','input error: EOF inside expression'),
 ('case-sensitive','(QUOTE a)\n(QUOTE A)\n','slisp> => a\nslisp> => A\nslisp> \n',None),
 ('program-wrapper','(PROGRAM ((F (X) (CAR X))) (F (QUOTE (A))))\n','slisp> => A\nslisp> \n',None),
 ('numeric-atoms','(QUOTE 123)\n','slisp> => 123\nslisp> \n',None),
 ('PRINT-raw-return','(PRINT (QUOTE EQ))\n','slisp> EQ=> #<raw 3584>\nslisp> \n',None),
 ('effect-before-error','(CONS (PRINT (QUOTE A)) UNKNOWN)\n(QUOTE NEXT)\n','slisp> Aslisp> => NEXT\nslisp> \n','evaluation error: unbound variable'),
 ('READ-list-lookahead','(READ)\n(A B) \n(QUOTE NEXT)\n','slisp> (A B) => (A . (B . NIL))\nslisp> => NEXT\nslisp> \n',None),
 ('READ-PRINT-CR','(PRINT (READ))\nA\r\n(QUOTE NEXT)\n','slisp> A\nA=> NIL\nslisp> => NEXT\nslisp> \n',None),
]
rows=[]
def clean(stderr):return '\n'.join(line for line in stderr.decode().splitlines() if not line.endswith('/bin/lean: OK'))
for name,input_text,expected,error in cases:
    process=subprocess.run(launcher,cwd=root,input=input_text.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
    stdout=process.stdout.decode().replace('\r\n','\n');stderr=clean(process.stderr)
    assert process.returncode==0,(name,process.returncode,stderr)
    assert stdout==expected,(name,'stdout',repr(stdout),repr(expected),stderr)
    if error is None:assert not stderr,(name,stderr)
    else:assert error in stderr,(name,stderr)
    rows.append(dict(case=name,status='passed',stdout=stdout,stderr=stderr))
    print('PASS source main '+name,flush=True)
with subprocess.Popen(launcher,cwd=root,stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as process:
    transcript=bytearray()
    def until(suffix):
        deadline=time.monotonic()+90
        while not transcript.endswith(suffix):
            remaining=deadline-time.monotonic();assert remaining>0,('interactive timeout',bytes(transcript))
            ready,_,_=select.select([process.stdout],[],[],remaining)
            assert ready,('interactive timeout',bytes(transcript))
            data=os.read(process.stdout.fileno(),4096);assert data,('interactive EOF',process.poll(),bytes(transcript))
            transcript.extend(data)
    until(b'slisp> ')
    process.stdin.write(b'(QUOTE FIRST)\n');process.stdin.flush();until(b'=> FIRST\nslisp> ')
    process.stdin.write(b'(PRINT (READ))\n');process.stdin.flush()
    process.stdin.write(b'LIVE\n');process.stdin.flush();until(b'=> #<raw 3584>\nslisp> ')
    process.stdin.write(b'(QUOTE NEXT)\n');process.stdin.flush();until(b'=> NEXT\nslisp> ')
    process.stdin.close();transcript.extend(process.stdout.read());stderr=clean(process.stderr.read())
    assert process.wait(timeout=90)==0 and not stderr,stderr
    assert transcript.decode()=='slisp> => FIRST\nslisp> LIVE\nLIVE=> #<raw 3584>\nslisp> => NEXT\nslisp> \n',repr(bytes(transcript))
    rows.append(dict(case='live-stdin-open',status='passed',stdout=transcript.decode()))
    print('PASS source main live-stdin-open',flush=True)
for text,expected in [('(CONS (QUOTE A) (QUOTE B))','(A . B)\n'),('(QUOTE 123)','123\n')]:
    p=subprocess.run(launcher+['--eval',text],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
    assert p.returncode==0 and p.stdout.decode()==expected and not clean(p.stderr),(text,p.stdout,p.stderr)
    rows.append(dict(case='eval-'+text,status='passed'))
p=subprocess.run(launcher+['--bad'],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
assert p.returncode==1 and 'usage: SourceMain' in clean(p.stderr)
rows.append(dict(case='invalid-cli',status='passed'))
request=json.loads((root/'build/source-requests.json').read_text())[0]
fixture=root/'build/source-cli-fixture.json';fixture.write_text(json.dumps(request))
p=subprocess.run(launcher+['--fixture',str(fixture)],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
assert p.returncode==0 and not clean(p.stderr)
assert json.loads(p.stdout)==json.loads((root/'build/source-results'/(request['name']+'.json')).read_text())
rows.append(dict(case='single-fixture-equals-batch',status='passed'))
for name,payload,error in [('unsafe-name',[dict(name='../bad',expression='NIL')],'unsafe batch name'),
    ('duplicate-names',[dict(name='same',expression='NIL')]*2,'duplicate batch name')]:
    path=root/'build/source-bad-requests.json';path.write_text(json.dumps(payload))
    p=subprocess.run(launcher+['--batch',str(path),str(root/'build/source-bad-output')],cwd=root,
        stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
    assert p.returncode==1 and error in clean(p.stderr),(name,p.returncode,p.stderr)
    rows.append(dict(case=name,status='passed'))
(root/'build/source-main-report.json').write_text(json.dumps(dict(entry='SectorLisp.Interpreter.main',cases=rows,status='tested-not-proved',
    source_sha256={path:hashlib.sha256((root/path).read_bytes()).hexdigest() for path in
        ['SlispInterpreter/Interactive.lean','SourceMain.lean','scripts/source-main-tests.py']}),indent=2)+'\n')
print(f'ALL {len(rows)} SOURCE CLI/INTERACTIVE CASES PASSED',flush=True)
