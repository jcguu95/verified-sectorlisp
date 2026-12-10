#!/usr/bin/env python3
"""Compile only the Wasm backend's import closure, through remote host compute."""
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
os.chdir(ROOT)
OUT = ROOT / '.lake/build/lib/lean'
ordered, visited = [], set()

def visit(module):
    if module in visited or module == 'Std' or module.startswith('Lean'):
        return
    path = ROOT.joinpath(*module.split('.')).with_suffix('.lean')
    if not path.is_file():
        raise RuntimeError('missing module: ' + module)
    visited.add(module)
    for dependency in re.findall(r'^import\s+(\S+)', path.read_text(), re.M):
        visit(dependency)
    ordered.append((module, path))

visit('WasmMain')
for module, path in ordered:
    destination = OUT.joinpath(*module.split('.')).with_suffix('.olean')
    destination.parent.mkdir(parents=True, exist_ok=True)
    print('COMPILE ' + module, flush=True)
    subprocess.run([str(ROOT/'scripts/wasm-lean'), '-o', str(destination),
                    str(path.relative_to(ROOT))], check=True)
(ROOT/'build').mkdir(exist_ok=True)
report = dict(status='compiled-not-tested', toolchain='leanprover/lean4:v4.35.0-rc3',
              source_sha256={str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
                             for _,p in ordered}, modules=len(ordered))
(ROOT/'build/wasm-build-report.json').write_text(json.dumps(report,indent=2)+'\n')
print('COMPILED WASM IMPORT CLOSURE:',len(ordered),flush=True)
