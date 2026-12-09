#!/usr/bin/env python3
"""Independent 16-bit x86 execution, only inside remote host detached compute.
Compare compiled bytes with the pinned official Sector Lisp binary and expected
results. Unicorn is an independent emulator, not the Lean target model.
"""
import hashlib,io,json,struct,sys,urllib.request,zipfile
from pathlib import Path
root=Path(__file__).resolve().parents[1]
target=root/'build/oracle-python'
sys.path.insert(0,str(target))
try:
    import unicorn
except ImportError:
    # remote host's canonical Python has no pip. Extract the pinned Linux wheel into
    # our own build directory, without modifying the shared Python runtime.
    url='https://files.pythonhosted.org/packages/e7/df/ded5e3684c2d7600b30cc8a7530277b8cb36644a1a9d34cade7ebb45604c/unicorn-2.1.4-cp37-abi3-manylinux_2_17_x86_64.manylinux2014_x86_64.whl'
    with urllib.request.urlopen(url,timeout=60) as response:
        wheel=response.read()
    assert hashlib.sha256(wheel).hexdigest()=='9d6e6dea140560de4ebd8446661f7ef84a357d428c14a3ef09dacd306ec8c239','Unicorn wheel hash mismatch'
    with zipfile.ZipFile(io.BytesIO(wheel)) as archive:
        archive.extractall(target)
    import unicorn
from unicorn import Uc,UC_ARCH_X86,UC_MODE_16,UC_HOOK_CODE
from unicorn.x86_const import UC_X86_REG_AX,UC_X86_REG_BX,UC_X86_REG_CX,UC_X86_REG_DX,UC_X86_REG_SP,UC_X86_REG_BP,UC_X86_REG_SI,UC_X86_REG_DI,UC_X86_REG_CS,UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS,UC_X86_REG_IP,UC_X86_REG_EFLAGS
binary=(root/'upstream/sectorlisp.bin').read_bytes()
assert hashlib.sha256(binary).hexdigest()=='0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953'
def execute(meta,code,official):
    u=Uc(UC_ARCH_X86,UC_MODE_16)
    u.mem_map(0,2*1024*1024)
    base=16*meta['segment']; memory=bytearray(65536)
    memory[meta['code_start']:meta['code_start']+len(code)]=code
    for row in meta['data']:memory[row['offset']]=row['byte']
    if official:memory[:471]=binary[:471]
    u.mem_write(base,bytes(memory))
    for reg in [UC_X86_REG_CS,UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS]:u.reg_write(reg,meta['segment'])
    for reg in [UC_X86_REG_AX,UC_X86_REG_BX,UC_X86_REG_BP,UC_X86_REG_SI,UC_X86_REG_DI]:u.reg_write(reg,0)
    u.reg_write(UC_X86_REG_CX,meta['initial_cx']);u.reg_write(UC_X86_REG_DX,meta['initial_dx']);u.reg_write(UC_X86_REG_EFLAGS,2)
    if official:
        entry=409;stop=65520
        u.reg_write(UC_X86_REG_AX,meta['source_root']);u.reg_write(UC_X86_REG_BX,2)
        u.reg_write(UC_X86_REG_SP,meta['initial_sp']-2)
        u.mem_write(base+meta['initial_sp']-2,struct.pack('<H',stop))
    else:entry=meta['entry'];stop=meta['exit'];u.reg_write(UC_X86_REG_SP,meta['initial_sp'])
    count=0
    errors={meta[k] for k in ['heap_error','stack_error','type_error','unbound_error','unmatched_error']}
    def hook(cpu,address,size,user):
        nonlocal count
        count+=1
        ip=cpu.reg_read(UC_X86_REG_IP)
        if address==base+stop:cpu.emu_stop()
        elif not official and ip in errors:raise RuntimeError('compiler runtime error '+str(ip))
    u.hook_add(UC_HOOK_CODE,hook)
    u.emu_start(base+entry,0,count=500000)
    assert u.reg_read(UC_X86_REG_IP)==stop,('fuel exhausted or incorrect exit',official,u.reg_read(UC_X86_REG_IP))
    assert u.reg_read(UC_X86_REG_SP)==meta['initial_sp'],'stack imbalance'
    assert u.reg_read(UC_X86_REG_DX)==meta['initial_dx'],'environment not restored'
    ax=u.reg_read(UC_X86_REG_AX);cx=u.reg_read(UC_X86_REG_CX)
    assert 32768<=cx<65536 and (cx-32768)%4==0,'invalid frontier'
    heap=bytes(u.mem_read(base+32768,cx-32768))
    assert bytes(u.mem_read(base+meta['code_start'],len(code)))==code,'compiled code overwritten'
    for row in meta['data']:
        if row['offset']<32768 and (not official or row['offset']>=471):
            assert u.mem_read(base+row['offset'],1)[0]==row['byte'],'symbol bytes overwritten'
    names={row['offset']:row['name'] for row in meta['symbols']}
    def render(ptr,fuel=4096):
        if fuel==0:raise RuntimeError('render exhausted')
        if ptr==0:return 'NIL'
        if ptr<32768:return names.get(ptr,'@'+str(ptr))
        assert (ptr-32768)%4==0,'unaligned pointer'
        p,q=struct.unpack('<HH',bytes(u.mem_read(base+ptr,4)))
        return '('+render(p,fuel-1)+' . '+render(q,fuel-1)+')'
    return {'ax':ax,'cx':cx,'heap':heap,'render':render(ax),'instructions':count}
rows=[]
for path in sorted((root/'build/oracles').glob('*.bin')):
    meta=json.loads(Path(str(path)+'.json').read_text());code=path.read_bytes();expected=path.with_suffix('.expected').read_text()
    native=execute(meta,code,False);source=execute(meta,code,True)
    assert native['render']==expected,(path.name,'compiler',native['render'],expected)
    assert source['render']==expected,(path.name,'official Sector Lisp',source['render'],expected)
    assert (native['ax'],native['cx'],native['heap'])==(source['ax'],source['cx'],source['heap']),(path.name,'native/official state mismatch')
    rows.append({'case':path.name,'result':expected,'native_instructions':native['instructions'],'official_instructions':source['instructions'],'code_sha256':hashlib.sha256(code).hexdigest()})
    print('PASS independent x86 compiler and official Sector Lisp: '+path.name,flush=True)
assert len(rows)>=27,'missing corpus exports'
report={'emulator':'Unicorn '+unicorn.__version__,'official_binary_sha256':hashlib.sha256(binary).hexdigest(),'cases':rows,'status':'tested-not-proved'}
(root/'build/native-oracle-report.json').write_text(json.dumps(report,indent=2)+'\n')
print('ALL '+str(len(rows))+' INDEPENDENT X86 DIFFERENTIAL CASES PASSED',flush=True)
