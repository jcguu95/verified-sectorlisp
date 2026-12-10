#!/usr/bin/env python3
"""Independent 16-bit x86 execution, only inside remote host detached compute.
Compare compiled bytes with the pinned official Sector Lisp binary and expected
results. Unicorn is an independent emulator, not the Lean target model.
"""
import hashlib,importlib,io,json,struct,sys,urllib.request,zipfile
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
    cached=root/'build/unicorn-linux.whl'
    if cached.exists():
        wheel=cached.read_bytes()
    else:
        with urllib.request.urlopen(url,timeout=30) as response:
            wheel=response.read()
    assert hashlib.sha256(wheel).hexdigest()=='9d6e6dea140560de4ebd8446661f7ef84a357d428c14a3ef09dacd306ec8c239','Unicorn wheel hash mismatch'
    with zipfile.ZipFile(io.BytesIO(wheel)) as archive:
        archive.extractall(target)
    importlib.invalidate_caches()
    import unicorn
from unicorn import Uc,UC_ARCH_X86,UC_MODE_16,UC_HOOK_CODE,UC_HOOK_INTR
assert unicorn.__version__=='2.1.4','expected pinned Unicorn 2.1.4'
from unicorn.x86_const import UC_X86_REG_AX,UC_X86_REG_BX,UC_X86_REG_CX,UC_X86_REG_DX,UC_X86_REG_SP,UC_X86_REG_BP,UC_X86_REG_SI,UC_X86_REG_DI,UC_X86_REG_CS,UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS,UC_X86_REG_IP,UC_X86_REG_EFLAGS
binary=(root/'upstream/sectorlisp.bin').read_bytes()
assert hashlib.sha256(binary).hexdigest()=='0d6ad163e77e89de7d0cc2eaa95136545bb28724165c60f71305a81335ead953'
def execute(meta,code,official,fixture=None,allow_error=False):
    u=Uc(UC_ARCH_X86,UC_MODE_16)
    u.mem_map(0,2*1024*1024)
    base=16*meta['segment']; memory=bytearray(65536)
    if meta.get('code_segment',meta['segment'])==meta['segment']:
        memory[meta['code_start']:meta['code_start']+len(code)]=code
    for row in meta['data']:memory[row['offset']]=row['byte']
    if official:memory[:471]=binary[:471]
    u.mem_write(base,bytes(memory))
    code_base=16*meta.get('code_segment',meta['segment'])
    if code_base!=base:
        u.mem_write(code_base+meta['code_start'],code)
        for row in meta.get('runtime_code',[]):u.mem_write(code_base+row['offset'],bytes([row['byte']]))
    for reg in [UC_X86_REG_DS,UC_X86_REG_ES,UC_X86_REG_SS]:u.reg_write(reg,meta['segment'])
    cs=meta['segment'] if official else meta.get('code_segment',meta['segment'])
    u.reg_write(UC_X86_REG_CS,cs)
    execution_base=16*cs
    for reg in [UC_X86_REG_AX,UC_X86_REG_BX,UC_X86_REG_BP,UC_X86_REG_SI,UC_X86_REG_DI]:u.reg_write(reg,0)
    u.reg_write(UC_X86_REG_CX,meta['initial_cx']);u.reg_write(UC_X86_REG_DX,meta['initial_dx']);u.reg_write(UC_X86_REG_EFLAGS,2)
    if official:
        entry=409;stop=65520
        u.reg_write(UC_X86_REG_AX,meta['source_root']);u.reg_write(UC_X86_REG_BX,2)
        u.reg_write(UC_X86_REG_SP,meta['initial_sp']-2)
        u.mem_write(base+meta['initial_sp']-2,struct.pack('<H',stop))
    else:entry=meta['entry'];stop=meta['exit'];u.reg_write(UC_X86_REG_SP,meta['initial_sp'])
    count=0
    keys=[ord(c)%256 for c in (fixture or {}).get('input','')];output=[];events=[]
    if fixture is not None:
        def walk(path):
            p=meta['source_root']
            for ch in path:
                assert p>=32768
                p=struct.unpack('<H',bytes(u.mem_read(base+p+(0 if ch=='A' else 2),2)))[0]
            return p
        mutations=[(m['event'],walk(m['fieldPath'][:-1])+(0 if m['fieldPath'][-1]=='A' else 2),walk(m['destPath'])) for m in fixture.get('mutations',[])]
        for vector,offset in [(16,512),(22,256)]:
            u.mem_write(4*vector,struct.pack('<HH',offset,0xf000))
            u.mem_write(0xf0000+offset,b'\xcf')
        def interrupt(cpu,vector,user):
            ax=cpu.reg_read(UC_X86_REG_AX)
            if vector==22:
                assert ax>>8==0 and keys,'unsupported or exhausted keyboard service'
                key=keys.pop(0);events.append(('keyboard',key));cpu.reg_write(UC_X86_REG_AX,key)
            elif vector==16:
                assert ax>>8==14,'unsupported video service'
                bx=cpu.reg_read(UC_X86_REG_BX);output.append(ax&255);events.append(('teletype',ax&255,bx>>8,bx&255))
            else:raise RuntimeError('unsupported INT '+str(vector))
            for event,offset,value in mutations:
                if event==len(events)-1:cpu.mem_write(base+offset,struct.pack('<H',value))
            sp=(cpu.reg_read(UC_X86_REG_SP)-6)&65535
            ss=16*cpu.reg_read(UC_X86_REG_SS)
            cpu.mem_write(ss+sp,struct.pack('<HHH',cpu.reg_read(UC_X86_REG_IP),cpu.reg_read(UC_X86_REG_CS),cpu.reg_read(UC_X86_REG_EFLAGS)&65535))
            cpu.reg_write(UC_X86_REG_SP,sp)
            cpu.reg_write(UC_X86_REG_EFLAGS,cpu.reg_read(UC_X86_REG_EFLAGS)&~0x300)
            offset,segment=struct.unpack('<HH',bytes(cpu.mem_read(4*vector,4)))
            cpu.reg_write(UC_X86_REG_CS,segment);cpu.reg_write(UC_X86_REG_IP,offset)
        u.hook_add(UC_HOOK_INTR,interrupt)
    errors={meta[k]:k[:-6] for k in ['heap_error','stack_error','symbol_error','type_error','unbound_error','unmatched_error'] if meta.get(k) is not None}
    terminal_reason='exit'
    def hook(cpu,address,size,user):
        nonlocal count,terminal_reason
        count+=1
        ip=cpu.reg_read(UC_X86_REG_IP)
        if address==execution_base+stop:cpu.emu_stop()
        elif not official and cpu.reg_read(UC_X86_REG_CS)==cs and ip in errors:
            if not allow_error:raise RuntimeError('compiler runtime error '+str(ip))
            terminal_reason=errors[ip];cpu.emu_stop()
    u.hook_add(UC_HOOK_CODE,hook)
    u.emu_start(execution_base+entry,0,count=1000000)
    if terminal_reason=='exit':
        assert u.reg_read(UC_X86_REG_IP)==stop,('fuel exhausted or incorrect exit',official,u.reg_read(UC_X86_REG_IP))
        assert u.reg_read(UC_X86_REG_SP)==meta['initial_sp'],'stack imbalance'
        assert u.reg_read(UC_X86_REG_DX)==meta['initial_dx'],'environment not restored'
    else:
        assert allow_error and not official
        assert u.reg_read(UC_X86_REG_CS)==cs and u.reg_read(UC_X86_REG_IP)==meta[terminal_reason+'_error']
    ax=u.reg_read(UC_X86_REG_AX);cx=u.reg_read(UC_X86_REG_CX)
    if terminal_reason=='exit':assert 32768<=cx<65536 and (cx-32768)%4==0,'invalid frontier'
    heap=bytes(u.mem_read(base+32768,max(0,cx-32768)))
    assert bytes(u.mem_read(code_base+meta['code_start'],len(code)))==code,'compiled code overwritten'
    for row in meta['data']:
        if terminal_reason=='exit' and row['offset']<32768 and (not official or row['offset']>=471):
            assert u.mem_read(base+row['offset'],1)[0]==row['byte'],'symbol bytes overwritten'
    names={row['offset']:row['name'] for row in meta['symbols']}
    def render(ptr,fuel=4096):
        if fuel==0:raise RuntimeError('render exhausted')
        if ptr==0:return 'NIL'
        if ptr<32768:
            if fixture is None:return names.get(ptr,'@'+str(ptr))
            raw=bytes(u.mem_read(base+ptr,4096))
            end=raw.find(b'\0')
            assert end>=0,'unterminated result name'
            return raw[:end].decode('latin1')
        assert (ptr-32768)%4==0,'unaligned pointer'
        p,q=struct.unpack('<HH',bytes(u.mem_read(base+ptr,4)))
        return '('+render(p,fuel-1)+' . '+render(q,fuel-1)+')'
    rendered=render(ax) if terminal_reason=='exit' and (fixture is None or fixture.get('result') is not None) else None
    registers={name:u.reg_read(reg) for name,reg in [
        ('ax',UC_X86_REG_AX),('bx',UC_X86_REG_BX),('cx',UC_X86_REG_CX),('dx',UC_X86_REG_DX),
        ('sp',UC_X86_REG_SP),('bp',UC_X86_REG_BP),('si',UC_X86_REG_SI),('di',UC_X86_REG_DI),
        ('cs',UC_X86_REG_CS),('ds',UC_X86_REG_DS),('es',UC_X86_REG_ES),('ss',UC_X86_REG_SS),('ip',UC_X86_REG_IP)]}
    flags=u.reg_read(UC_X86_REG_EFLAGS)
    registers['flags']={name:bool(flags&(1<<bit)) for name,bit in [('cf',0),('pf',2),('zf',6),('sf',7),('of',11),('df',10)]}
    return dict(registers,status=terminal_reason,heap=heap,render=rendered,instructions=count,output=output,events=events,keys=keys,data=bytes(u.mem_read(base,4096)))
if __name__=='__main__':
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
