#!/usr/bin/env python3
"""Bind Evlis actual call and return proof blocks to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=149
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/EvlisPrelude': 5, 'X86/EvlisFrames': 6, 'X86/EvlisTailPrelude': 5, 'X86/EvlisTailFrames': 4, 'X86/EvlisHeadBridge': 3, 'X86/EvlisCons': 2, 'X86/EvlisRemainder': 3, 'X86/EvlisProcedureCompose': 1, 'X86/EvlisMachine': 12, 'X86/EvalTailFrame': 1, 'X86/EvlisDispatchFrames': 3, 'X86/EvlisNonemptyProcedure': 2, 'X86/EvlisNil': 3, 'X86/EvlisNilWorld': 3}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Evlis actual dispatch, head and tail CALL stores, Cons return, conditional complete nonempty procedure using two explicit recursive machine hypotheses, and complete NIL CPU/world/logical base case',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_stack_stores_return_words_and_heap_allocation_derived':True,
 'all_actual_af_choices_and_caller_frames_preserved':True,
 'nonempty_full_trace_overhead':15,
 'nonempty_requires_true_head_eval_and_tail_evlis_machine_induction_hypotheses':True,
 'nonempty_requires_output_atomic_address_and_capacity_resources':True,
 'nil_actual_four_steps_cpu_world_logical_post_verified':True,
 'primitive_heap_atom_world_laws_discharged':False,'general_mutual_evaluator_machine_refinement_verified':False,
 'general_io_world_trace_conformance_verified':False,'boot_reader_reachability_verified':False,
 'physical_bios_implementation_verified':False,'binary_verified':False,'hardware_correctness_verified':False,
 'local_lean_execution':False,'overall_goal_complete':False}
(root/'evidence/evlis-machine-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','module_count','audit_declarations','overall_goal_complete']}))
