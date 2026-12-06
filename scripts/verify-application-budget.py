#!/usr/bin/env python3
"""Bind exact GC budgets and full application composition to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=192
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/GcCopyBudget':2,'X86/GcCollectionBudget':3,'X86/EvalGcTailBudget':2,'X86/EvalGcProcedureBudget':1,'X86/EvalApplicationContinuation':1,'X86/EvalApplicationDispatch':4,'X86/EvalApplicationEntry':4,'X86/EvalApplicationProcedure':1}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Exact functional car-first GC instruction budgets and full Eval409 application trace with explicit true Evlis/Apply machine hypotheses',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_stack_stores_return_words_and_heap_allocation_derived':True,
 'all_actual_af_choices_and_caller_frames_preserved':True,
 'full_application_requires_true_evlis_and_apply_machine_hypotheses':True,
 'functional_copy_run_result_and_exact_budget_derived':True,
 'arbitrary_logical_heapcollect_order_determinism_claimed':False,
 'primitive_heap_atom_world_laws_discharged':False,'general_mutual_evaluator_machine_refinement_verified':False,
 'general_io_world_trace_conformance_verified':False,'boot_reader_reachability_verified':False,
 'physical_bios_implementation_verified':False,'binary_verified':False,'hardware_correctness_verified':False,
 'local_lean_execution':False,'overall_goal_complete':False}
(root/'evidence/application-budget-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','module_count','audit_declarations','overall_goal_complete']}))
