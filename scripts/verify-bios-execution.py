#!/usr/bin/env python3
"""Bind the CPU/world execution bridge to sealed remote host kernel evidence."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=102
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
archives={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
proofs=[]
for module,count in [('BiosExecution',7),('EvalPrintEqBiosExecution',4)]:
 path='SectorLisp/X86/'+module+'.lean';a=archives[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Actual CPU execution with ordered external service annotations, and the initialized 112-step Eval identity-handler fixture; general evaluator IO and physical firmware remain unproved',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':2,'audit_declarations':11,'proofs':proofs,
 'annotated_execution_forgets_to_actual_architecture_steps':True,'observed_events_fold_to_final_world':True,
 'initialized_112_cpu_world_execution_verified':True,'normal_cpu_instruction_count':108,'actual_int_firmware_iret_chunks':2,
 'initialized_example_event_order':['E','Q'],'identity_handler_model_explicit':True,
 'bios_body_trace_service_and_vector_match_obligations_explicit':True,
 'retained_lisp_print_nil_rule_unchanged':True,'general_io_world_trace_conformance_verified':False,
 'general_evaluator_machine_refinement_verified':False,'physical_bios_implementation_verified':False,
 'boot_reader_reachability_verified':False,'binary_verified':False,'hardware_correctness_verified':False,
 'local_lean_execution':False,'overall_goal_complete':False}
(root/'evidence/bios-execution-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','module_count','audit_declarations','initialized_112_cpu_world_execution_verified','overall_goal_complete']}))
