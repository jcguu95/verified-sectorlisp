#!/usr/bin/env python3
"""Bind general evaluator proof blocks to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=135
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/ApplyLambda': 9, 'X86/AssocMachine': 13, 'X86/AssocRefinement': 6, 'X86/EvalAtomDispatch': 19, 'X86/ApplyDispatch': 10, 'X86/ApplyPrelude': 3, 'X86/ApplyBodyEntry': 2, 'AssemblyHeapInvariant': 6, 'AssemblyEvalInvariant': 6, 'X86/AssemblyHeapRep': 11, 'AssemblyAtomInvariant': 9, 'AssemblyWorldInvariant': 5, 'X86/EvalCellDispatch': 5, 'X86/EvalCellHeader': 11, 'X86/CarMachine': 4, 'X86/EvalQuoteTail': 4, 'X86/EvalQuoteRefinement': 3, 'X86/EvalProcedurePost': 3, 'X86/ApplyProcedurePost': 3, 'X86/ApplyAnonymousProcedure': 1, 'X86/EvalAtomRefinement': 6, 'X86/AssocUniformBudget': 9, 'X86/RuntimeWorldBridge': 3, 'X86/EvalNilWorld': 3}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'General finite lookup and NIL/symbol/QUOTE machine base cases, actual anonymous body entry, conditional anonymous procedure composition, and structural heap/atom/world invariants; full mutual machine refinement and concrete primitive laws remain open',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'finite_assoc_actual_execution_and_all_observed_trace_post_verified':True,
 'nil_symbol_quote_machine_base_cases_verified':True,
 'symbol_uniform_budget_verified':'4*misses+11 for all admitted TEST AF choices and all actual traces of that budget',
 'actual_anonymous_apply_body_entry_verified':True,'anonymous_return_composition_requires_true_recursive_body_machine_ih':True,
 'structural_mutual_heap_atom_world_invariants_verified_under_explicit_primitive_laws':True,
 'primitive_heap_atom_world_laws_discharged':False,'nil_actual_cpu_world_logical_return_coupled_verified':True,'ordinary_runtime_world_bridge_requires_actual_prefix_decode_coverage':True,
 'logical_liveness_atom_code_symbol_layout_capacity_are_distinct':True,
 'retained_lisp_print_nil_rule_unchanged':True,'general_mutual_evaluator_machine_refinement_verified':False,
 'general_io_world_trace_conformance_verified':False,'boot_reader_reachability_verified':False,
 'physical_bios_implementation_verified':False,'binary_verified':False,'hardware_correctness_verified':False,
 'local_lean_execution':False,'overall_goal_complete':False}
(root/'evidence/general-evaluator-proof-block-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','module_count','audit_declarations','overall_goal_complete']}))
