#!/usr/bin/env python3
"""remote-only standalone Lean 8086 interpreter vs independent Unicorn CPU.

Regenerate compiler artifacts first. The interpreter receives files, not an AST
or expected Lisp value. Any comparison failure makes the detached job fail.
"""
import hashlib,json,re,shutil,subprocess
from pathlib import Path
from native_oracle import execute,unicorn,Uc,UC_ARCH_X86,UC_MODE_16,UC_HOOK_CODE
from unicorn.x86_const import (UC_X86_REG_AX,UC_X86_REG_BX,UC_X86_REG_CX,UC_X86_REG_DX,
    UC_X86_REG_SP,UC_X86_REG_BP,UC_X86_REG_SI,UC_X86_REG_DI,UC_X86_REG_CS,
    UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS,UC_X86_REG_IP,UC_X86_REG_EFLAGS)

root=Path(__file__).resolve().parents[1]
pins=json.loads((root/'model-pins.json').read_text())
for module,digest in pins['sha256'].items():
    path=root.joinpath(*module.split('.')).with_suffix('.lean')
    assert hashlib.sha256(path.read_bytes()).hexdigest()==digest,('modified semantic snapshot',module)
def command(*args):
    subprocess.run(list(map(str,args)),cwd=root,check=True)
command('/usr/bin/python3.9',root/'scripts/build.py','--check-only','--interpreter-build-only')
tests=subprocess.run([str(root/'scripts/lean'),'--run','X86Tests.lean'],cwd=root,
    text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
print(tests.stdout,flush=True)
(root/'build').mkdir(exist_ok=True)
(root/'build/interpreter-unit-output.txt').write_text(tests.stdout)
tests.check_returncode()
assert sum(line.startswith('PASS interpreter ') for line in tests.stdout.splitlines())==11
# The memory-cache utility is shared with the older model runner: rerun its
# full mandatory regression, and regenerate fuzz artifacts at this revision.
command('/usr/bin/python3.9',root/'scripts/emulator-check.py')
command('/usr/bin/python3.9',root/'scripts/fuzz-emulator.py')

requests=[]; fixtures={}; paths={}; groups={}; expectations={}
def add(name,path,fixture,group,expected='exit'):
    assert re.fullmatch(r'[A-Za-z0-9_-]+',name),('invalid batch name',name)
    assert name not in paths,('duplicate batch name',name)
    requests.append(dict(name=name,binary=str(path.relative_to(root)),
        metadata=str(Path(str(path)+'.json').relative_to(root)),
        input=fixture.get('input',''),mutations=fixture.get('mutations',[])))
    fixtures[name]=fixture;paths[name]=path;groups[name]=group;expectations[name]=expected
def artifact_name(group,path):
    # Corpus stems can include '.lisp'; batch names deliberately forbid dots.
    return group+'-'+re.sub(r'[^A-Za-z0-9_-]','_',path.stem)
for path in sorted((root/'build/full-oracles').glob('*.bin')):
    add(artifact_name('full',path),path,json.loads(path.with_suffix('.fixture.json').read_text()),'full')
fuzz=json.loads((root/'build/fuzz-cases.json').read_text())
for case in fuzz:
    add('fuzz-'+case['name'],root/'build/fuzz-oracles'/(case['name']+'.bin'),case,'fuzz')
for path in sorted((root/'build/full-errors').glob('*.bin')):
    fixture=json.loads(path.with_suffix('.fixture.json').read_text())
    add(artifact_name('capacity',path),path,fixture,'capacity',fixture['expected_error'])

raw_directory=root/'build/interpreter-raw'
shutil.rmtree(raw_directory,ignore_errors=True);raw_directory.mkdir()
raw_cases=[
    ('word-overflow',bytes.fromhex('b8 ff 7f bb 01 00 01 d8'),[],{'ax':32768,'flags':{'of':True,'sf':True,'cf':False}}),
    ('memory-byte-word',bytes.fromhex('b8 03 12 bb 00 02 89 07 8b 0f 8a 17'),[],{'ax':0x1203,'cx':0x1203,'dx':3}),
    ('call-ret',bytes.fromhex('b8 05 00 bb 02 00 e8 04 00 01 d8 eb 08 53 bb 03 00 01 d8 5b c3'),[],{'ax':10,'sp':32768}),
    ('conditional-branch',bytes.fromhex('b8 ff ff 3d ff ff 74 03 b8 00 00 bb 77 77'),[],{'ax':65535,'bx':0x7777}),
    ('rep-movsb',bytes.fromhex('be 00 02 bf 00 03 b9 03 00 f3 a4'),
        [{'offset':512+i,'byte':byte} for i,byte in enumerate(b'ABC')],{'si':515,'di':771,'cx':0}),
    ('larger-than-sector',bytes.fromhex('b8 34 12')*300,[],{'ax':0x1234}),
    ('segment-transfer',bytes.fromhex('0e 1f b8 34 12 bb 00 02 89 07'),[],{'ds':8192,'ax':0x1234,'sp':32768}),
]
raw_expected={}
for name,code,data,golden in raw_cases:
    path=raw_directory/(name+'.bin');path.write_bytes(code)
    meta=dict(segment=1984,code_segment=8192,entry=4096,code_start=4096,
        code_bytes=len(code),exit=4096+len(code),initial_cx=32768,initial_dx=0,
        initial_sp=32768,source_root=0,heap_error=None,stack_error=None,
        symbol_error=None,runtime_code=[],data=data)
    Path(str(path)+'.json').write_text(json.dumps(meta)+'\n')
    add('raw-'+name,path,{},'raw');raw_expected['raw-'+name]=golden

request_path=root/'build/interpreter-requests.json'
request_path.write_text(json.dumps(requests,indent=2)+'\n')
out=root/'build/interpreter-results'
shutil.rmtree(out,ignore_errors=True)
command(root/'scripts/lean','--run','X86Main.lean','--batch',request_path,out)

registers=[('ax',UC_X86_REG_AX),('bx',UC_X86_REG_BX),('cx',UC_X86_REG_CX),('dx',UC_X86_REG_DX),
    ('sp',UC_X86_REG_SP),('bp',UC_X86_REG_BP),('si',UC_X86_REG_SI),('di',UC_X86_REG_DI),
    ('cs',UC_X86_REG_CS),('ds',UC_X86_REG_DS),('es',UC_X86_REG_ES),('ss',UC_X86_REG_SS),('ip',UC_X86_REG_IP)]
flag_bits=[('cf',0),('pf',2),('zf',6),('sf',7),('of',11),('df',10)]
def raw_unicorn(meta,code):
    cpu=Uc(UC_ARCH_X86,UC_MODE_16);cpu.mem_map(0,2*1024*1024)
    cpu.mem_write(16*meta['code_segment']+meta['code_start'],code)
    for write in meta['data']:cpu.mem_write(16*meta['segment']+write['offset'],bytes([write['byte']]))
    for _,reg in registers[:8]:cpu.reg_write(reg,0)
    for reg in [UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS]:cpu.reg_write(reg,meta['segment'])
    cpu.reg_write(UC_X86_REG_CS,meta['code_segment']);cpu.reg_write(UC_X86_REG_SP,meta['initial_sp'])
    cpu.reg_write(UC_X86_REG_CX,meta['initial_cx']);cpu.reg_write(UC_X86_REG_DX,meta['initial_dx'])
    cpu.reg_write(UC_X86_REG_EFLAGS,2)
    count=0
    def hook(cpu,address,size,user):
        nonlocal count
        if cpu.reg_read(UC_X86_REG_CS)==meta['code_segment'] and cpu.reg_read(UC_X86_REG_IP)==meta['exit']:
            cpu.emu_stop()
        else:count+=1
    cpu.hook_add(UC_HOOK_CODE,hook)
    cpu.emu_start(16*meta['code_segment']+meta['entry'],0,count=10000)
    assert cpu.reg_read(UC_X86_REG_IP)==meta['exit'],'raw Unicorn did not exit'
    result={name:cpu.reg_read(reg) for name,reg in registers}
    flags=cpu.reg_read(UC_X86_REG_EFLAGS)
    result.update(flags={name:bool(flags&(1<<bit)) for name,bit in flag_bits},instructions=count,
        data=bytes(cpu.mem_read(16*cpu.reg_read(UC_X86_REG_DS),4096)),events=[],keys=[],output=[])
    return result

rows=[]
report_path=root/'build/interpreter-check-report.json'
def save(failure=None):
    report=dict(status='failed' if failure else 'tested-not-proved',emulator='Unicorn '+unicorn.__version__,
        loader_execution_checks=11,public_cli_checks=0 if failure else 2,full_cases=128,fuzz_cases=len(fuzz),
        unit_output_sha256=hashlib.sha256(tests.stdout.encode()).hexdigest(),
        distinct_fuzz_inputs=len({(case['expression'],case['input']) for case in fuzz}),
        capacity_cases=5,raw_machine_cases=len(raw_cases),passing_cases=len(rows),cases=rows,failure=failure,
        comparisons=['status','8 registers','4 segments','IP','defined flags (AF excluded)',
            'data','live heap','ordered BIOS events','remaining keys','output','preserved code'],
        compiler_model_checks=json.loads((root/'build/emulator-check-report.json').read_text())['full_model_checks'],
        source_sha256={str(path.relative_to(root)):hashlib.sha256(path.read_bytes()).hexdigest()
            for path in [root/'X86Main.lean',root/'X86Tests.lean',root/'model-pins.json']+
            sorted((root/'SlispCompiler').glob('*.lean'))+
            [root/'scripts'/name for name in ['interpreter-check.py','native_oracle.py','build.py']]})
    report_path.write_text(json.dumps(report,indent=2)+'\n')
for request in requests:
    name=request['name'];path=paths[name];meta=json.loads(Path(str(path)+'.json').read_text());code=path.read_bytes()
    lean=json.loads((out/(name+'.json')).read_text())
    try:
        assert lean['status']==expectations[name],('terminal',lean['status'],expectations[name])
        assert lean['code_preserved'],('high code overwritten',name)
        if groups[name]=='capacity':assert lean['ip']==meta[expectations[name]+'_error']
        oracle=raw_unicorn(meta,code) if groups[name]=='raw' else execute(meta,code,False,fixtures[name],allow_error=groups[name]=='capacity')
        if groups[name]!='raw':assert oracle['status']==expectations[name],('Unicorn terminal',oracle['status'])
        for field in [name for name,_ in registers]+['flags','data','events','keys','output']:
            expected=oracle[field]
            if field=='data':expected=list(expected)
            if field=='events':expected=[list(event)+([0] if event[0]=='keyboard' else []) for event in expected]
            assert lean[field]==expected,(field,lean[field] if field not in ['data','events'] else 'Lean',expected if field not in ['data','events'] else 'Unicorn')
        if groups[name]!='raw':
            assert lean['heap']==list(oracle['heap']),('heap',name)
        else:
            # Unicorn calls its code hook for REP iterations, while Lean
            # executes REP as one architectural instruction. Do not equate
            # those diagnostic counters; check actual CPU/memory effects.
            if name!='raw-rep-movsb':assert lean['instructions']==oracle['instructions']
            for field,expected in raw_expected[name].items():
                if field=='flags':
                    for flag,value in expected.items():assert lean['flags'][flag]==value,(flag,value)
                else:assert lean[field]==expected,(field,expected)
            if name=='raw-rep-movsb':assert lean['data'][768:771]==list(b'ABC')
        rows.append(dict(name=name,artifact=str(path.relative_to(root)),group=groups[name],status=lean['status'],instructions=lean['instructions'],
            binary_sha256=hashlib.sha256(code).hexdigest(),metadata_sha256=hashlib.sha256(Path(str(path)+'.json').read_bytes()).hexdigest(),
            snapshot_sha256=hashlib.sha256((out/(name+'.json')).read_bytes()).hexdigest()))
        if len(rows)%50==0:print(f'PASS standalone Lean/Unicorn {len(rows)}/{len(requests)}',flush=True)
    except Exception as error:
        save(dict(name=name,error=repr(error)));raise
assert {group:sum(row['group']==group for row in rows) for group in ['full','fuzz','capacity','raw']}==dict(full=128,fuzz=636,capacity=5,raw=7)

# Exercise the thin public CLI, not just its namespaced batch routine.
first=requests[0]
fixture_path=root/'build/interpreter-cli-input.json'
fixture_path.write_text(json.dumps(dict(input=first['input'],mutations=first['mutations'])))
cli=subprocess.run([str(root/'scripts/lean'),'--run','X86Main.lean',first['binary'],first['metadata'],str(fixture_path)],
    cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
assert cli.returncode==0,cli.stderr
assert json.loads(cli.stdout)==json.loads((out/(first['name']+'.json')).read_text()),'single CLI differs from batch'
invalid=root/'build/interpreter-invalid.json'
bad=json.loads((root/first['metadata']).read_text());bad['code_bytes']+=1
invalid.write_text(json.dumps(bad))
cli=subprocess.run([str(root/'scripts/lean'),'--run','X86Main.lean',first['binary'],str(invalid)],
    cwd=root,text=True,stdout=subprocess.PIPE,stderr=subprocess.PIPE)
assert cli.returncode==1 and 'binary length does not match metadata' in cli.stderr
save()
print(f'ALL STANDALONE LEAN INTERPRETER CHECKS PASSED: 128 full, 636 generated (502 distinct), 5 capacities, 7 raw CPU, 11 loader/execution, 2 CLI; tested-not-proved',flush=True)
