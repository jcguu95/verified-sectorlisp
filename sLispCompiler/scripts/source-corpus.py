#!/usr/bin/env python3
"""Pure source corpus assembly, independent of compiler artifacts."""
import json,re,runpy
from pathlib import Path
root=Path(__file__).resolve().parents[1]

def corpus():
    rows=[]
    for path in sorted((root/'tests/positive').glob('*.lisp')):
        rows.append(dict(name=path.name,expression=path.read_text(),result=path.with_suffix('.expected').read_text().strip()))
    for name in ['anonymous-lambda','canonical-function-wrapper','function-as-argument',
        'returned-function','constructed-function','function-name-shadowing','duplicate-parameter-binding']:
        rows.append(dict(name=name,expression=(root/'tests/pending'/(name+'.lisp')).read_text(),
            result=(root/'tests/pending'/(name+'.expected')).read_text().strip()))
    for name in ['bios-fixtures','full-fixtures']:
        rows+=json.loads((root/'tests'/(name+'.json')).read_text())
    assert len(rows)==128,len(rows)
    groups={}; original={}
    for row in rows:
        previous=row['name']; row['name']='full-'+re.sub(r'[^A-Za-z0-9_-]','_',previous)
        original[row['name']]=previous;groups[row['name']]='full'
    fuzz=runpy.run_path(str(root/'scripts/source-fuzz.py'))['cases']
    assert len(fuzz)==636
    for row in fuzz:
        row['name']='fuzz-'+row['name'];groups[row['name']]='fuzz';original[row['name']]=row['name']
    rows+=fuzz
    boundaries=[]
    for length in [31,32,33,40,41,42,254,255,256,257]:
        boundaries.append(dict(name=f'boundary-cache-{length}',expression='(CONS (READ) (READ))',input='N'*length+' B '))
    boundaries.append(dict(name='boundary-long-atom',expression='(READ)',input='N'*512+' ',result='N'*512))
    for name,input_text,result in [
        ('dot','(A . B) ','(A . (. . (B . NIL)))'),('closing',') ',')'),
        ('empty','() ','NIL'),('punctuation','(\' " ! . ;) ','(\' . (" . (! . (. . (; . NIL)))))'),
        ('numeric','123 ','123')]:
        boundaries.append(dict(name='boundary-read-'+name,expression='(READ)',input=input_text,result=result))
    for row in boundaries:groups[row['name']]='boundary';original[row['name']]=row['name']
    rows+=boundaries
    assert len({row['name'] for row in rows})==len(rows)
    return rows,groups,original

if __name__=='__main__':
    rows,groups,_=corpus()
    print(json.dumps({'full':sum(groups[r['name']]=='full' for r in rows),
        'generated':sum(groups[r['name']]=='fuzz' for r in rows),
        'boundaries':sum(groups[r['name']]=='boundary' for r in rows),
        'distinct_generated':len({(r['expression'],r.get('input','')) for r in rows if groups[r['name']]=='fuzz'})},indent=2))
