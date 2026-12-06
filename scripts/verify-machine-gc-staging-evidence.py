#!/usr/bin/env python3
"""Verify the current staging proof against source-bound remote host evidence; no Lean."""
import hashlib
import json
import re
import subprocess
import sys
from pathlib import Path

root=Path(__file__).resolve().parents[1]
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
def read(name): return json.loads((root/name).read_text())
allowed={'propext','Classical.choice','Quot.sound'}
prefix=sys.argv[1] if len(sys.argv)>1 else 'machine-gc-staging'
assert prefix in {'machine-gc-staging','machine-gc-stack'}
archive=read('evidence/'+prefix+'-artifact-archive.json')
main=read('evidence/'+archive['main_job']+'-receipt.json')
def closure(path,seen):
    if path in seen:return
    seen.add(path)
    for name in re.findall(r'^import (SectorLisp[^\s]+)',(root/path).read_text(),re.M):
        closure(name.replace('.','/')+'.lean',seen)
sources=set()
closure(main['source_path'],sources)
assert sources=={a['source_path'] for a in archive['artifacts']}
records=[]
for a in archive['artifacts']:
    r=read('evidence/'+a['job_id']+'-receipt.json')
    assert r['state']=='succeeded' and r['exit_code']==0
    assert r['source_path']==a['source_path']
    assert sha(root/r['source_path'])==a['source_sha256']==r['source_sha256']
    assert sha(root/a['path'])==a['sha256']==r['artifact_sha256']
    assert sha(root/r['artifact_path'])==r['artifact_sha256']
    text=(root/('evidence/'+a['job_id']+'-log.log')).read_text()
    assert sha(root/('evidence/'+a['job_id']+'-log.log'))==r['output_sha256']
    assert 'sorryAx' not in text and 'error:' not in text
    declarations=[]
    for theorem,deps in re.findall(r"'([^']+)' (depends on axioms: \[[^\]]*\]|does not depend on any axioms)",text):
        ns=re.findall(r'\[([^\]]*)\]',deps)
        names=ns[0].split(', ') if ns else []
        assert set(names)<=allowed
        declarations.append({'theorem':theorem,'axioms':names})
    requested=re.findall(r'^#print axioms ([\w.]+)',(root/r['source_path']).read_text(),re.M)
    assert set(requested)<={d['theorem'] for d in declarations},a['job_id']
    assert not re.search(r'\b(sorry|admit|axiom)\b',(root/r['source_path']).read_text())
    records.append({'job_id':a['job_id'],'receipt_repo_head':r['repo_head'],
        'source_sha256':r['source_sha256'],'artifact_sha256':r['artifact_sha256'],
        'log_sha256':r['output_sha256'],'declarations':declarations})
b=archive['source_bundle']
assert sha(root/b['path'])==b['sha256']
assert subprocess.check_output(['git','bundle','list-heads',b['path']],cwd=root,text=True).strip()==b['heads']
assert b['heads']==main['repo_head']+' HEAD'
for a in archive['artifacts']:
    data=subprocess.check_output(['git','show',main['repo_head']+':'+a['source_path']],cwd=root)
    assert hashlib.sha256(data).hexdigest()==a['source_sha256']
mainRecords=next(r for r in records if r['job_id']==archive['main_job'])['declarations']
assert len(mainRecords)==(18 if prefix=='machine-gc-staging' else 17)
(root/('evidence/'+prefix+'-axiom-audit.json')).write_text(json.dumps(records,indent=2)+'\n')
report={'fixed_binary_sha256':sha(root/'machine/sectorlisp.bin'),
'current_import_closure_verified':True,'archived_artifacts':len(records),
'main_job':archive['main_job'],'main_axiom_declaration_records':len(mainRecords),
'recursive_gc_machine_refinement_verified':False,
'forward_byte_move_machine_refinement_verified':False,
'whole_gc_resource_bounds_verified':False,
'evaluator_machine_refinement_verified':False,
'architectural_specification_audited':False,'symbols_io_bios_verified':False,
'binary_verified':False,'local_lean_execution':False}
if prefix=='machine-gc-staging':
    report.update({'original_source_fields_unadjusted':True,'scratch_fields_preadjusted':True,
    'initial_staged_heap_from_machine_heap_kernel_checked':True,
    'actual_cons_preserves_staged_heap_kernel_checked':True,
    'mapped_pointer_bounds_kernel_checked':True,
    'actual_sub_add_ret_three_fetched_steps_kernel_checked':True,
    'word_arithmetic_equals_logical_renumbering_kernel_checked':True,
    'adjustment_tail_and_old_return_preserve_staged_heap_kernel_checked':True,
    'contract':'StagedHeap; actual Cons layout and capacity; encoded child pointers allowed in old/scratch region; adjustment starts at IP=324 with scratch AX, base SI, mark DX and loaded fixed code'})
else:
    report.update({'stack_store_code_and_heap_separation_derived':True,
    'stack_store_preserves_staged_heap_kernel_checked':True,
    'caller_upper_byte_frame_kernel_checked':True,
    'stack_word_readback_kernel_checked':True,
    'stack_decrement_no_wrap_kernel_checked':True,
    'actual_push_call_preserve_staged_heap_and_code_kernel_checked':True,
    'contract':'StackWordLayout: boot CS/SS, stack store offset >=512 and offset+1<32768; StagedHeap: boot DS and allocated fields below next<8192; decrement:512+d<=SP and SP+1<32768'})
(root/('evidence/'+prefix+'-verification.json')).write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report,indent=2))
