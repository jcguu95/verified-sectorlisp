#!/usr/bin/env python3
"""Verify receipt-bound conditional Cons execution evidence; never execute Lean."""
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
subprocess.run([sys.executable, str(root/'scripts/verify-machine-evidence.py')], check=True, stdout=subprocess.DEVNULL)
base = read('evidence/machine-core-verification.json')
jobs = ['machine-memory-r1-v2', 'machine-loaded-code-r1-v3', 'machine-cons-r1-v1', 'machine-cons-audit-r1-v1']
imports = ['machine-bytes-r1-v1', 'machine-state-r1-v1', 'machine-core-r1-v1']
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
saved=read('evidence/machine-cons-artifact-archive.json')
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
(root/'evidence/machine-cons-axiom-audit.json').write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':base['fixed_binary_sha256'],
    'loaded_code_fetch_kernel_checked':True,
    'cons_six_steps_from_memory_kernel_checked':True,
    'cons_four_byte_fields_kernel_checked':True,
    'cons_code_and_return_preservation_kernel_checked':True,
    'cons_resource_separation_derived':True,
    'cons_register_flags_and_memory_frame_kernel_checked':True,
    'strict_frontier_no_wrap_kernel_checked':True,
    'contract':'CS=DS=SS=0x7c0; BX=2; 0x8000<=CX; CX+4<0x10000; 512<=SP; SP+1<0x8000; fixed code loaded; IP=240',
    'environment':'atomic modeled CPU steps with no asynchronous intervention; architectural model audit remains open',
    'architectural_specification_audited':False,
    'lisp_heap_representation_verified':False,
    'gc_machine_refinement_verified':False,
    'evaluator_machine_refinement_verified':False,
    'symbols_io_bios_verified':False,'binary_verified':False,
    'local_lean_execution':False,'lean_jobs':jobs,
    'axiom_declaration_records':sum(len(r['declarations']) for r in records)}
(root/'evidence/machine-cons-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
