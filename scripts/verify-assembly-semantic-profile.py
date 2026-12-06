#!/usr/bin/env python3
"""Verify bindings for assembly-profile source review; no Lean or machine execution."""
import hashlib,json,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(path):return hashlib.sha256(path.read_bytes()).hexdigest()
r=json.loads((root/'evidence/assembly-semantic-profile.json').read_text())
for path,digest in r['retained_files'].items():assert sha(root/path)==digest,path
head=r['source_snapshot_head']
subprocess.run(['git','merge-base','--is-ancestor',head,'HEAD'],cwd=root,check=True)
for path,digest in r['source_snapshot_sha256'].items():
 data=subprocess.check_output(['git','show',head+':'+path],cwd=root)
 assert hashlib.sha256(data).hexdigest()==digest,path
b=(root/'machine/sectorlisp.bin').read_bytes()
assert hashlib.sha256(b).hexdigest()==r['fixed_binary_sha256']
for name,offset in r['builtin_symbol_offsets'].items():
 expected=name.encode('ascii')+bytes(1)
 assert b[offset:offset+len(expected)]==expected,(name,offset)
text=(root/r['design_reference']['text_path']).read_text()
assert r['design_reference']['print_return_quote'] in text
assert '( X X X X )' in text
for field in ['evaluator_machine_refinement_verified','print_machine_return_verified',
              'pairlis_machine_precedence_verified','binary_verified']:
 assert r[field] is False,field
print(json.dumps({'source_snapshot_verified':head,'retained_files_verified':len(r['retained_files']),
 'builtin_symbol_byte_slices_verified':len(r['builtin_symbol_offsets']),
 'print_return_design_quote_verified':True,'verification_scope':'source/design-review provenance only',
 'evaluator_machine_refinement_verified':False,'binary_verified':False},indent=2))
