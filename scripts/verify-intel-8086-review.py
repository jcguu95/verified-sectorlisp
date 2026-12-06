#!/usr/bin/env python3
"""Check retained human ISA review bindings; this does not run Lean or validate hardware."""
import hashlib
import json
import subprocess
from pathlib import Path
root = Path(__file__).resolve().parents[1]
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
review = json.loads((root/'evidence/intel-8086-cons-gc-review.json').read_text())
assert review['architectural_specification_audited'] is False
assert review['hardware_correctness_proved'] is False
assert review['binary_verified'] is False
assert review['local_lean_execution'] is False
for path,digest in review['retained_files'].items():
    assert sha(root/path)==digest,path
head = review['source_snapshot_head']
subprocess.run(['git','merge-base','--is-ancestor',head,'HEAD'],cwd=root,check=True)
for path,digest in review['source_snapshot_sha256'].items():
    source = subprocess.check_output(['git','show',head+':'+path],cwd=root)
    assert hashlib.sha256(source).hexdigest()==digest,path
binary = (root/'machine/sectorlisp.bin').read_bytes()
assert hashlib.sha256(binary).hexdigest()==review['fixed_binary_sha256']
assert len(binary)==512
assert {r['offset'] for r in review['instruction_sites']} == {
    240,242,244,246,249,250,304,306,308,310,312,315,316,317,320,321,324,326,328}
for row in review['instruction_sites']:
    assert binary[row['offset']:row['offset']+row['length']].hex()==row['bytes']
assert review['visually_reviewed_pdf_pages']==[35,54,55,58,59,67,68,69,258,259,261,262,263,265,266]
assert review['manual_pdf_sha256']=='717194ec03520d6499a40523abdfd4ed15a2b8ccc45a21c653e2b443c248664c'
print(json.dumps({'retained_files_verified':len(review['retained_files']),
                  'source_snapshot_verified':head,
                  'instruction_byte_sites_verified':len(review['instruction_sites']),
                  'verification_scope':'hash/provenance checks for a human source/specification review',
                  'architectural_specification_audited':False,'hardware_correctness_proved':False,
                  'binary_verified':False,'local_lean_execution':False},indent=2))
