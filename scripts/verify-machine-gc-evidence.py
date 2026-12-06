#!/usr/bin/env python3
"""Verify receipt-bound extended GC instructions and the fetched stopping path evidence; never execute Lean."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path
from machine_evidence import verify_historical, historical_source

root = Path(__file__).resolve().parents[1]
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()
def read(path):
    return json.loads((root/path).read_text())
subprocess.run([sys.executable, str(root/'scripts/verify-machine-heap-evidence.py')], check=True, stdout=subprocess.DEVNULL)
base = read('evidence/machine-heap-verification.json')
jobs = ['machine-gc-core-r1-v1','machine-gc-loaded-r1-v1','machine-gc-cons-r1-v1',
        'machine-gc-heap-r1-v1','machine-gc-stop-r1-v3','machine-gc-audit-r1-v1']
imports = ['gc-model-v1','machine-bytes-r1-v1','machine-state-r1-v1','machine-memory-r1-v2']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
records = []
for job in jobs:
    r = read('evidence/'+job+'-receipt.json')
    assert r['state']=='succeeded' and r['exit_code']==0
    assert sha(root/r['source_path'])==r['source_sha256']
    assert sha(root/r['artifact_path'])==r['artifact_sha256']
    source_text=(root/r['source_path']).read_text()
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
    requested=re.findall(r'^#print axioms (\S+)$',source_text,re.M)
    assert requested==[d['theorem'] for d in declarations] and requested
    records.append({'job_id':job,'receipt_repo_head':r['repo_head'],
        'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],
        'log_sha256':r['output_sha256'],'declarations':declarations})
saved=read('evidence/machine-gc-artifact-archive.json')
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
(root/'evidence/machine-gc-axiom-audit.json').write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':base['fixed_binary_sha256'],
    'gc_body_opcode_rules_kernel_checked':True,
    'add_sub_cmp_defined_status_flags_modeled':True,
    'flags_preservation_restricted_to_preserving_instructions':True,
    'cons_heap_and_lisp_refinement_rechecked_in_extended_model':True,
    'gc_atom_old_cell_four_fetched_steps_kernel_checked':True,
    'gc_stopping_heap_memory_return_preservation_kernel_checked':True,
    'gc_stopping_branch_derived_from_lisp_pointer_encoding':True,
    'gc_stopping_return_word_bounds_kernel_checked':True,
    'contract':'MachineHeap; fixed code loaded; IP=304; root encoded in DI; mark encoded in DX; mark<=next; bounded atom/old-cell pointer; boot CS/SS and return stack within [512,0x8000)',
    'architectural_specification_audited':False,
    'recursive_gc_machine_refinement_verified':False,
    'forward_byte_move_machine_refinement_verified':False,
    'evaluator_machine_refinement_verified':False,
    'symbols_io_bios_verified':False,'binary_verified':False,
    'local_lean_execution':False,'lean_jobs':jobs,
    'axiom_declaration_records':sum(len(r['declarations']) for r in records)}
(root/'evidence/machine-gc-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
