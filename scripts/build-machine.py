#!/usr/bin/env python3
"""Build the fixed 8086 bytes with existing GNU binutils; no Lean invocation or model verification."""
import hashlib
import json
import os
import platform
import re
import subprocess
import tarfile
from pathlib import Path

if platform.system() != 'Linux' or platform.machine() not in ('x86_64', 'AMD64'):
    raise SystemExit('This builder requires Linux on x86-64 with the existing GNU binutils')
for tool in ('as', 'ld', 'objcopy', 'objdump', 'nm'):
    if not (Path('/usr/bin') / tool).is_file():
        raise SystemExit('Required existing GNU binutils tool is missing: ' + tool)
root = Path(__file__).resolve().parents[1]
os.chdir(root)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def run(args):
    result = subprocess.run(args, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True)
    if result.stderr:
        print(result.stderr, end='', flush=True)
    return result.stdout
upstream = json.loads(Path('upstream-manifest.json').read_text())
for name, expected in upstream['files'].items():
    assert sha(Path('upstream') / name) == expected
out = Path('build/machine-fixed')
out.mkdir(parents=True, exist_ok=True)
commands = [
    ['/usr/bin/as', '-g', '-o', str(out/'sectorlisp.o'), 'upstream/sectorlisp.S'],
    ['/usr/bin/ld', '-T', 'upstream/sectorlisp.lds', '-o', str(out/'sectorlisp.bin.dbg'), str(out/'sectorlisp.o')],
    ['/usr/bin/objcopy', '-S', '-O', 'binary', str(out/'sectorlisp.bin.dbg'), str(out/'sectorlisp.bin')],
]
for command in commands:
    print('BUILD_COMMAND ' + json.dumps(command), flush=True)
    run(command)
binary = (out/'sectorlisp.bin').read_bytes()
assert len(binary) == 512, len(binary)
assert binary[-2:] == b'\x55\xaa'
assert binary[:6] == b'NIL\x00T\x00'
nm = run(['/usr/bin/nm', '-n', str(out/'sectorlisp.bin.dbg')])
(out/'symbols.txt').write_text(nm)
symbols = {}
for line in nm.splitlines():
    match = re.fullmatch(r'([0-9a-fA-F]+)\s+([A-Za-z])\s+(\S+)', line)
    if match:
        symbols[match[3]] = int(match[1], 16)
entries = ['_start','start','begin','main','Gc','Eval','Evlis','Apply','Pairlis','Assoc','Cons',
           'Car','Cdr','Read','PrintObject','Builtin','Intern','GetToken','Evcon']
assert all(name in symbols for name in entries)
# Decode independently at each reachable offset. Linear disassembly misses the
# Cdr entry inside the immediate of Assoc's byte-overlap instruction.
cache = {}
pattern = re.compile(r'^\s*([0-9a-f]+):\s+((?:[0-9a-f]{2}\s+)+)\s*(\S.*)$')
def decode(offset):
    if offset in cache:
        return cache[offset]
    text = run(['/usr/bin/objdump','-D','-b','binary','-m','i8086','-M','intel','--insn-width=16',
                '--start-address='+str(offset),'--stop-address='+str(min(512,offset+15)),str(out/'sectorlisp.bin')])
    for line in text.splitlines():
        match = pattern.match(line)
        if match and int(match[1],16) == offset:
            values = bytes.fromhex(match[2])
            assert binary[offset:offset+len(values)] == values
            instruction = match[3].strip()
            assert '(bad)' not in instruction and not instruction.startswith('.byte'), (offset,instruction)
            cache[offset] = {'offset':offset,'length':len(values),'bytes':values.hex(),
                             'instruction':instruction,'successors':[]}
            return cache[offset]
    raise AssertionError(('no instruction',offset,text))
queue = [symbols[name] for name in entries]
seen = set()
while queue:
    offset = queue.pop()
    if offset in seen:
        continue
    assert 0 <= offset < 512, offset
    seen.add(offset)
    site = decode(offset)
    instruction = site['instruction']
    mnemonic = instruction.split()[0]
    following = offset + site['length']
    edges = []
    if mnemonic in ('ret','retf','iret','hlt'):
        pass
    elif mnemonic == 'jmp' or mnemonic.startswith('j') or mnemonic.startswith('loop') or mnemonic == 'call':
        targets = re.findall(r'0x([0-9a-f]+)',instruction)
        assert targets, (offset,instruction)
        edges.append(int(targets[-1],16))
        if mnemonic != 'jmp':
            edges.append(following)
    else:
        edges.append(following)
    site['successors'] = edges
    queue.extend(edges)
sites = [cache[offset] for offset in sorted(seen)]
(out/'instruction-sites.json').write_text(json.dumps({'scope':'conservative static control-flow closure; not a Lean proof',
    'entrypoints':{name:symbols[name] for name in entries},'sites':sites},indent=2)+'\n')
(out/'disassembly.txt').write_text(run(['/usr/bin/objdump','-D','-b','binary','-m','i8086','-M','intel',
    '--insn-width=16',str(out/'sectorlisp.bin')]))
tools = {}
for name in ['as','ld','objcopy','objdump','nm']:
    path = Path('/usr/bin')/name
    tools[name] = {'path':str(path),'realpath':str(path.resolve()),'sha256':sha(path),
                   'version':run([str(path),'--version']).splitlines()[0]}
files = {str(p.relative_to(out)):sha(p) for p in sorted(out.iterdir()) if p.is_file() and p.name!='build-manifest.json'}
manifest = {'upstream_commit':upstream['commit'],'partition':1,'binary_size':len(binary),
            'binary_sha256':sha(out/'sectorlisp.bin'),'source_sha256':sha(Path('upstream/sectorlisp.S')),
            'linker_script_sha256':sha(Path('upstream/sectorlisp.lds')),'commands':commands,'tools':tools,
            'repo_head':run(['git','rev-parse','HEAD']).strip(),'files':files,
            'entrypoints':{name:symbols[name] for name in entries},'instruction_sites':len(sites),
            'mnemonics':sorted({s['instruction'].split()[0] for s in sites}),
            'formal_machine_verification':False}
(out/'build-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
archive = Path('build/sectorlisp-machine-artifacts.tar')
with tarfile.open(archive,'w') as tar:
    for path in sorted(out.iterdir()):
        if path.is_file():
            info = tar.gettarinfo(str(path),arcname=path.name)
            info.uid=info.gid=0;info.uname=info.gname='';info.mtime=0
            with path.open('rb') as data:
                tar.addfile(info,data)
print('MACHINE_BUILD_RESULT '+json.dumps({'archive_path':str(archive),'archive_sha256':sha(archive),
      'manifest_sha256':sha(out/'build-manifest.json'),'binary_sha256':manifest['binary_sha256'],
      'binary_size':len(binary),'entrypoints':manifest['entrypoints'],'instruction_sites':len(sites),
      'mnemonics':manifest['mnemonics']}),flush=True)
