#!/usr/bin/env python3
"""A single detached remote host job: Lean build, actual Wasm tests, evidence archive."""
import hashlib
import json
import subprocess
import tarfile
from pathlib import Path

root = Path(__file__).resolve().parents[1]
for script in ['wasm-build.py','wasm-check.py','wasm-unit-check.py']:
    subprocess.run(['/usr/bin/python3.9',str(root/'scripts'/script)],cwd=root,check=True)
paths = ['build/wasm-build-report.json','build/wasm-report.json','build/wasm-unit-report.json',
         'build/wasm-requests.json','build/wasm-results','build/wasm-units']
manifest = dict(source_sha256={str(p.relative_to(root)):hashlib.sha256(p.read_bytes()).hexdigest()
    for p in sorted(root.rglob('*')) if p.is_file() and
    (p.suffix in ('.lean','.wat') or p.parent==root/'scripts') and
    not any(part in ('build','.lake','.git','__pycache__') for part in p.relative_to(root).parts)},
    input_sha256={name:hashlib.sha256((root/name).read_bytes()).hexdigest() for name in
    ['build/wasm-reference.tar.gz','build/unicorn-linux.whl','build/wasmtime-Linux-x86_64/engine.whl']})
(root/'build/wasm-manifest.json').write_text(json.dumps(manifest,indent=2)+'\n')
paths.append('build/wasm-manifest.json')
with tarfile.open(root/'build/wasm-validation-artifacts.tar.gz','w:gz') as archive:
    for path in paths:archive.add(root/path,arcname=path)
print('WASM_ARCHIVE_SHA256',hashlib.sha256((root/'build/wasm-validation-artifacts.tar.gz').read_bytes()).hexdigest(),flush=True)
