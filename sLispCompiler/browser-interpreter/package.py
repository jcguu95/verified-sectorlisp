#!/usr/bin/env python3
from pathlib import Path
import base64,json,hashlib
root=Path(__file__).resolve().parent
binary=root.joinpath('interpreter.wasm').read_bytes()
worker='const WASM_BYTES=Uint8Array.from(atob('+json.dumps(base64.b64encode(binary).decode())+'),c=>c.charCodeAt(0));\n'
worker+=root.joinpath('interpreter.js').read_text()+'\n'+root.joinpath('worker.js').read_text()
html=root.joinpath('demo-template.html').read_text().replace('__WORKER_SOURCE__',json.dumps(worker).replace('<','\\u003c'))
root.joinpath('sectorlisp.html').write_text(html)
root.joinpath('worker-bundle.js').write_text(worker)
print('sectorlisp.html',len(html.encode()),'bytes',hashlib.sha256(html.encode()).hexdigest())
