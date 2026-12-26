#!/usr/bin/env python3
"""Extract sealed observations without executing archived tools or dependencies."""
import argparse,json,tarfile,hashlib
from pathlib import Path
root=Path(__file__).resolve().parent
parser=argparse.ArgumentParser(description=__doc__)
parser.add_argument('--archive',type=Path,default=root.parent/'evidence/wasm-acceptance-01-artifacts.tar.gz')
p=parser.parse_args().archive
assert hashlib.sha256(p.read_bytes()).hexdigest()=='82716dd1fdad830b7fabeca38cd37b2946ca49c1e1c2203dab20d867e61ab49f'
with tarfile.open(p) as t:
 requests=json.load(t.extractfile('build/wasm-requests.json'));cases=[]
 for r in requests:
  stem='build/wasm-results/'+r['name']
  cases.append(dict(request=r,metadata=json.load(t.extractfile(stem+'.json')),expected=json.load(t.extractfile(stem+'.snapshot.json'))))
(root/'evidence/corpus.json').write_text(json.dumps(cases,separators=(',',':')))
print('Extracted',len(cases),'sealed cases')
