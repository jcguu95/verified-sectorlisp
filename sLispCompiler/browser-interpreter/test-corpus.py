#!/usr/bin/env python3
"""Extract sealed observations without executing archived tools or dependencies."""
import json,tarfile,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
p=root.parent/'evidence/wasm-acceptance-01-artifacts.tar.gz'
assert hashlib.sha256(p.read_bytes()).hexdigest()=='6918d973aaa94ca0894096345a47d125fc8018f15aa1154b318b458fbb71e389'
with tarfile.open(p) as t:
 requests=json.load(t.extractfile('build/wasm-requests.json'));cases=[]
 for r in requests:
  stem='build/wasm-results/'+r['name']
  cases.append(dict(request=r,metadata=json.load(t.extractfile(stem+'.json')),expected=json.load(t.extractfile(stem+'.snapshot.json'))))
(root/'evidence/corpus.json').write_text(json.dumps(cases,separators=(',',':')))
print('Extracted',len(cases),'sealed cases')
