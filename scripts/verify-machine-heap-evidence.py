#!/usr/bin/env python3
"""Verify receipt-bound Lisp heap representation and Cons allocation evidence; never execute Lean."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads((root/path).read_text())
subprocess.run([sys.executable, str(root/'scripts/verify-machine-cons-evidence.py')], check=True, stdout=subprocess.DEVNULL)
base = read('evidence/machine-cons-verification.json')
jobs = ['machine-heap-rep-r1-v2', 'machine-heap-rep-audit-r1-v1']
imports = ['gc-model-v1','machine-bytes-r1-v1','machine-state-r1-v1','machine-core-r1-v1',
           'machine-memory-r1-v2','machine-loaded-code-r1-v3','machine-cons-r1-v2']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
records = []
for job in jobs:
    r = read('evidence/'+job+'-receipt.json')
    assert r['state']=='succeeded' and r['exit_code']==0
    assert sha(root/r['source_path'])==r['source_sha256']
    assert sha(root/r['artifact_path'])==r['artifact_sha256']
    path = root/('evidence/'+job+'-log.log')
    assert sha(path)==r['output_sha256']
    text = path.read_text()
    assert 'sorryAx' not in text
    declarations=[]
    for theorem, detail in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)", text):
        groups=re.findall(r'\[([^\]]*)\]', detail)
        axioms=groups[0].split(', ') if groups else []
        assert set(axioms)<=allowed
        declarations.append({'theorem':theorem,'axioms':axioms})
    requested=re.findall(r'^#print axioms (\S+)$',(root/r['source_path']).read_text(),re.M)
    assert requested==[d['theorem'] for d in declarations] and requested
    records.append({'job_id':job,'receipt_repo_head':r['repo_head'],
        'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],
        'log_sha256':r['output_sha256'],'declarations':declarations})
saved=read('evidence/machine-heap-artifact-archive.json')
assert {a['job_id'] for a in saved['artifacts']}==set(jobs+imports)
for item in saved['artifacts']:
    r=read('evidence/'+item['job_id']+'-receipt.json')
    assert sha(root/item['path'])==item['sha256']==r['artifact_sha256']
    assert sha(root/r['source_path'])==r['source_sha256']
bundle=saved['source_bundle']
assert sha(root/bundle['path'])==bundle['sha256']
assert subprocess.check_output(['git','bundle','list-heads',bundle['path']],cwd=root,text=True).strip()==bundle['heads']
audit=read('evidence/'+jobs[-1]+'-receipt.json')
assert bundle['heads']==audit['repo_head']+' HEAD'
(root/'evidence/machine-heap-axiom-audit.json').write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':base['fixed_binary_sha256'],
    'four_byte_pointer_encoding_kernel_checked':True,
    'whole_allocated_heap_representation_defined':True,
    'pointer_encoding_injective_kernel_checked':True,
    'unsigned_gc_stopping_test_equivalence_kernel_checked':True,
    'cons_old_heap_fields_preserved_kernel_checked':True,
    'cons_alloc_heap_refinement_kernel_checked':True,
    'cons_lisp_value_refinement_kernel_checked':True,
    'contract':'MachineHeap with bounded atom/cell pointers; initial fixed code and IP=240; ConsLayout; next+1<8192; encoded car/cdr; represented inputs for the value theorem',
    'architectural_specification_audited':False,
    'recursive_gc_machine_refinement_verified':False,
    'evaluator_machine_refinement_verified':False,
    'symbols_io_bios_verified':False,'binary_verified':False,
    'local_lean_execution':False,'lean_jobs':jobs,
    'axiom_declaration_records':sum(len(r['declarations']) for r in records)}
(root/'evidence/machine-heap-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
