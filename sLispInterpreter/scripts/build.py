#!/usr/bin/env python3
"""remote-only direct Sector Lisp interpreter build and acceptance."""
import hashlib,os,re,subprocess,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
os.chdir(ROOT)
if '--check-only' not in sys.argv:
    subprocess.run(['/usr/bin/python3.9',str(ROOT/'scripts/source-check.py')],check=True)
    raise SystemExit(0)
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
roots = ['SlispInterpreter','SourceMain','SourceTests']
for mod in roots:visit(mod)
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
