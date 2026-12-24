#!/usr/bin/env python3
from pathlib import Path
import base64,json,hashlib
root=Path(__file__).resolve().parent
binary=root.joinpath('interpreter.wasm').read_bytes()
worker='const WASM_BYTES=Uint8Array.from(atob('+json.dumps(base64.b64encode(binary).decode())+'),c=>c.charCodeAt(0));\n'
worker+=root.joinpath('interpreter.js').read_text()+'\n'+root.joinpath('worker.js').read_text()
names=['cons','lambda','cond','read','gc','recursive','metacircular','church','reverse','differentiate','flatten','lookup','map','filter']
examples={name:[root.joinpath('examples',name+'.lisp').read_text(),'(A B) ' if name=='read' else '',name in names[5:]] for name in names}
html=root.joinpath('demo-template.html').read_text().replace('__EXAMPLES__',json.dumps(examples).replace('<','\\u003c')).replace('__WORKER_SOURCE__',json.dumps(worker).replace('<','\\u003c')).replace('__MATRIX_RAIN__',root.joinpath('matrix-rain.js').read_text())
root.joinpath('sectorlisp.html').write_text(html)
root.joinpath('worker-bundle.js').write_text(worker)
print('sectorlisp.html',len(html.encode()),'bytes',hashlib.sha256(html.encode()).hexdigest())
