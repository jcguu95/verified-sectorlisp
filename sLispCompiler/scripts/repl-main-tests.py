#!/usr/bin/env python3
"""remote host only: exercise the actual namespaced IO main through its thin launcher."""
import hashlib,json,os,select,subprocess,time
from pathlib import Path

root=Path(__file__).resolve().parents[1]
cases=[
    ('EOF','', 'slisp> \n',None),
    ('multiple-rounds','(QUOTE A)\n(QUOTE B)\n','slisp> => A\nslisp> => B\nslisp> \n',None),
    ('multiline','(CONS\n(QUOTE A)\n(QUOTE B))\n','slisp> ... ... => (A . B)\nslisp> \n',None),
    ('blank-lines','\n\nNIL\n','slisp> => NIL\nslisp> \n',None),
    ('compile-error-recovery',')\n(QUOTE RECOVER)\n','slisp> slisp> => RECOVER\nslisp> \n','compile error:'),
    ('runtime-error-recovery','(PROGRAM ((F () (F))) (F))\n(QUOTE RECOVER)\n','slisp> slisp> => RECOVER\nslisp> \n','execution error: stack exhausted'),
    ('READ-PRINT-input-ownership','(PRINT (READ))\nA\n(QUOTE NEXT)\n','slisp> A\nA\n=> NIL\nslisp> => NEXT\nslisp> \n',None),
    ('READ-name-next-round','(READ)\nRUNTIME\n(QUOTE RUNTIME)\n','slisp> RUNTIME\n=> RUNTIME\nslisp> => RUNTIME\nslisp> \n',None),
    ('READ-EOF','(READ)\n','slisp> slisp> \n','execution error: EOF during READ'),
    ('incomplete-EOF','(CONS\n','slisp> ... ','input error: EOF inside expression'),
    ('case-sensitive','(QUOTE a)\n(QUOTE A)\n','slisp> => a\nslisp> => A\nslisp> \n',None),
    ('program-wrapper','(PROGRAM ((F (X) (CAR X))) (F (QUOTE (A))))\n','slisp> => A\nslisp> \n',None),
]
rows=[]
for name,input_text,expected,error in cases:
    process=subprocess.run([str(root/'scripts/lean'),'--run','ReplMain.lean'],cwd=root,
        input=input_text.encode(),stdout=subprocess.PIPE,stderr=subprocess.PIPE,timeout=90)
    stdout=process.stdout.decode().replace('\r\n','\n')
    stderr=process.stderr.decode()
    lines=[line for line in stderr.splitlines() if not line.endswith('/bin/lean: OK')]
    stderr='\n'.join(lines)
    assert process.returncode==0,(name,process.returncode,stderr)
    assert stdout==expected,(name,'stdout',repr(stdout),repr(expected),stderr)
    if error is None:assert not stderr,(name,stderr)
    else:assert error in stderr,(name,stderr)
    rows.append({'case':name,'status':'passed','stdout':stdout,'stderr':stderr})
    print('PASS actual REPL main '+name,flush=True)

# Keep stdin open: prompt/result flushing and READ ownership must work before
# EOF, not only when communicate() supplies the whole transcript at once.
with subprocess.Popen([str(root/'scripts/lean'),'--run','ReplMain.lean'],cwd=root,
        stdin=subprocess.PIPE,stdout=subprocess.PIPE,stderr=subprocess.PIPE) as process:
    transcript=bytearray()
    def until(suffix):
        deadline=time.monotonic()+90
        while not transcript.endswith(suffix):
            remaining=deadline-time.monotonic()
            assert remaining>0,('interactive timeout',bytes(transcript))
            ready,_,_=select.select([process.stdout],[],[],remaining)
            assert ready,('interactive timeout',bytes(transcript))
            data=os.read(process.stdout.fileno(),4096)
            assert data,('interactive EOF',process.poll(),bytes(transcript))
            transcript.extend(data)
    until(b'slisp> ')
    process.stdin.write(b'(QUOTE FIRST)\n');process.stdin.flush()
    until(b'=> FIRST\nslisp> ')
    process.stdin.write(b'(PRINT (READ))\n');process.stdin.flush()
    process.stdin.write(b'LIVE\n');process.stdin.flush()
    until(b'=> NIL\nslisp> ')
    process.stdin.write(b'(QUOTE NEXT)\n');process.stdin.flush()
    until(b'=> NEXT\nslisp> ')
    process.stdin.close()
    transcript.extend(process.stdout.read())
    stderr=process.stderr.read().decode()
    assert process.wait(timeout=90)==0,stderr
    stdout=transcript.decode().replace('\r\n','\n')
    assert stdout=='slisp> => FIRST\nslisp> LIVE\nLIVE\n=> NIL\nslisp> => NEXT\nslisp> \n',repr(stdout)
    assert all(line.endswith('/bin/lean: OK') for line in stderr.splitlines()),stderr
    rows.append({'case':'live-stdin-open','status':'passed','stdout':stdout})
    print('PASS actual REPL main live-stdin-open',flush=True)
(root/'build/repl-main-report.json').write_text(json.dumps({
    'entry':'SlispCompiler.Repl.main','cases':rows,'status':'tested-not-proved',
    'source_sha256':{path:hashlib.sha256((root/path).read_bytes()).hexdigest() for path in
        ['SlispCompiler/Repl.lean','ReplMain.lean','SlispCompiler/FullCompiler.lean']}},indent=2)+'\n')
print(f'ALL {len(rows)} ACTUAL REPL MAIN CASES PASSED',flush=True)
