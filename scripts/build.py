#!/usr/bin/env python3
"""Run only through remote host detached compute. Compile the exact import closure."""
import hashlib,json,os,re,subprocess,sys,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
OUT=ROOT/'.lake/build/lib/lean'
OUT.mkdir(parents=True,exist_ok=True)
visited=set(); ordered=[]
def visit(mod):
    if mod in visited or mod=='Std' or mod.startswith('Lean'):return
    path=ROOT.joinpath(*mod.split('.')).with_suffix('.lean')
    if not path.exists():raise RuntimeError(f'missing module {mod}')
    visited.add(mod)
    for dep in re.findall(r'^import\s+(\S+)',path.read_text(),re.M):visit(dep)
    ordered.append((mod,path))
for mod in ['SlispCompiler','Main','Tests','BiosTests','FullTests']:visit(mod)
for mod,path in ordered:
    dest=OUT.joinpath(*mod.split('.')).with_suffix('.olean')
    dest.parent.mkdir(parents=True,exist_ok=True)
    digest=hashlib.sha256(path.read_bytes()).hexdigest()
    stamp=dest.with_suffix('.source-sha')
    deps=re.findall(r'^import\s+(\S+)',path.read_text(),re.M)
    needs=not dest.exists() or not stamp.exists() or stamp.read_text()!=digest
    if not needs:
        needs=any(OUT.joinpath(*d.split('.')).with_suffix('.olean').exists() and OUT.joinpath(*d.split('.')).with_suffix('.olean').stat().st_mtime>dest.stat().st_mtime for d in deps)
    if needs:
        print('COMPILE '+mod,flush=True)
        subprocess.run([str(ROOT/'scripts/lean'),'-o',str(dest),str(path.relative_to(ROOT))],check=True)
        stamp.write_text(digest)
print('Compiled import closure:',len(ordered),'modules',flush=True)
if '--check-only' not in sys.argv:
    tests=subprocess.run([str(ROOT/'scripts/lean'),'--run','Tests.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(tests.stdout,flush=True)
    (ROOT/'build').mkdir(exist_ok=True)
    (ROOT/'build/test-output.txt').write_text(tests.stdout)
    tests.check_returncode()
    demo=ROOT/'examples/first-atom.lisp'
    (ROOT/'build').mkdir(exist_ok=True)
    subprocess.run([str(ROOT/'scripts/lean'),'--run','Main.lean',str(demo),'build/first-atom.bin'],check=True)
    binary=ROOT/'build/first-atom.bin'
    metadata=ROOT/'build/first-atom.bin.json'
    report={'toolchain':'leanprover/lean4:v4.35.0-rc3','modules':len(ordered),'source_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for _,p in ordered},'binary_sha256':hashlib.sha256(binary.read_bytes()).hexdigest(),'binary_bytes':binary.stat().st_size,'metadata_sha256':hashlib.sha256(metadata.read_bytes()).hexdigest(),'status':'tested-not-proved','full_language_complete':False,'corpus_sha256':{str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((ROOT/'tests').rglob('*')) if p.is_file()},'test_output_sha256':hashlib.sha256(tests.stdout.encode()).hexdigest(),'passing_lines':sum(line.startswith('PASS ') for line in tests.stdout.splitlines())}
    (ROOT/'build/test-report.json').write_text(json.dumps(report,indent=2)+'\n')
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/native_oracle.py')],check=True)
    bios=subprocess.run([str(ROOT/'scripts/lean'),'--run','BiosTests.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    print(bios.stdout,flush=True)
    (ROOT/'build/bios-test-output.txt').write_text(bios.stdout)
    bios.check_returncode()
    full_output=[]
    with subprocess.Popen([str(ROOT/'scripts/lean'),'--run','FullTests.lean'],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT) as full:
        for line in full.stdout:
            print(line,end='',flush=True);full_output.append(line)
        full.wait()
        (ROOT/'build/full-test-output.txt').write_text(''.join(full_output))
        if full.returncode:raise subprocess.CalledProcessError(full.returncode,full.args)
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/full_native_oracle.py')],check=True)
