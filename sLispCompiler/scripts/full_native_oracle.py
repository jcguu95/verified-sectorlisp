#!/usr/bin/env python3
"""Run only on remote host. Independent x86 and software INT/IRET BIOS profile."""
import hashlib,json
from pathlib import Path
from native_oracle import execute,root,unicorn
rows=[]
for path in sorted((root/'build/full-oracles').glob('*.bin')):
    meta=json.loads(Path(str(path)+'.json').read_text());code=path.read_bytes()
    fixture=json.loads(path.with_suffix('.fixture.json').read_text())
    native=execute(meta,code,False,fixture);source=execute(meta,code,True,fixture)
    for field in ['ax','cx','heap','bp','events','keys','data']:
        assert native[field]==source[field],(path.name,field,'native/official mismatch')
    for result in [native,source]:
        assert result['output']==fixture.get('output',[]),(path.name,'output',result['output'])
        if fixture.get('rawAX') is not None:assert result['ax']==fixture['rawAX'],(path.name,'AX',result['ax'])
        if fixture.get('result') is not None:assert result['render']==fixture['result'],(path.name,'result',result['render'])
    rows.append({'case':path.name,'native_instructions':native['instructions'],'official_instructions':source['instructions'],'code_sha256':hashlib.sha256(code).hexdigest()})
    print('PASS independent full x86 native/original: '+path.name,flush=True)
assert len(rows)==128,('missing full corpus exports',len(rows))
print('ALL '+str(len(rows))+' INDEPENDENT FULL X86 CASES PASSED',flush=True)

capacities=[]
for path in sorted((root/'build/full-errors').glob('*.bin')):
    meta=json.loads(Path(str(path)+'.json').read_text());fixture=json.loads(path.with_suffix('.fixture.json').read_text())
    try:execute(meta,path.read_bytes(),False,fixture)
    except RuntimeError as error:
        expected=meta[fixture['expected_error']+'_error']
        assert str(error)=='compiler runtime error '+str(expected),(path.name,str(error))
    else:raise AssertionError((path.name,'capacity test unexpectedly succeeded'))
    capacities.append({'case':path.name,'expected_error':fixture['expected_error']})
    print('PASS independent full x86 capacity: '+path.name,flush=True)
assert len(capacities)==5,('missing capacity exports',len(capacities))
(root/'build/full-native-oracle-report.json').write_text(json.dumps({
    'emulator':'Unicorn '+unicorn.__version__,'cases':rows,'capacities':capacities,
    'status':'tested-not-proved'},indent=2)+'\n')
