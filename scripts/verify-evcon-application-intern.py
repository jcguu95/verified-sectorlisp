#!/usr/bin/env python3
"""Bind Evcon, application-call and Intern proof blocks to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=192
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/EvalCondDispatch': 4, 'X86/EvconPrelude': 5, 'X86/EvconFrames': 6, 'X86/EvconReturn': 9, 'X86/EvconSelected': 5, 'X86/EvconSkip': 4, 'X86/EvconBranches': 3, 'X86/EvconPredicateBridge': 4, 'X86/EvconProcedureCompose': 5, 'X86/EvconProcedure': 2, 'X86/EvalCondProcedure': 2, 'X86/InternCompare': 2, 'X86/InternScanStep': 2, 'X86/SymbolScanRep': 5, 'X86/InternTokenCompare': 2, 'X86/InternScanLoop': 2, 'X86/EvalApplicationPrelude': 5, 'X86/EvalApplicationFrames': 6, 'X86/EvalApplyPrelude': 3, 'X86/EvalApplyFrames': 6, 'X86/EvalEvlisBridge': 3, 'X86/EvalGcPadding': 8, 'X86/CoreControlFlags': 3, 'X86/EvalGcTail': 2, 'X86/EvalGcProcedurePost': 2, 'X86/EvalApplyBridge': 1, 'X86/EvalApplicationCalls': 1, 'X86/InternMismatch':2, 'X86/InternScanSuffix':2, 'X86/InternTokenMismatch':3, 'X86/InternMismatchPrelude':2, 'X86/InternCandidateSkip':2, 'X86/InternMatchReturn':2, 'X86/InternCandidateReload':2, 'X86/InternCandidatePrelude':2}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Actual Evcon selected and skipped full traces with explicit recursive machine hypotheses; outer COND and application call plus proved GC post composition; represented Intern comparison, mismatch skipping, successful match return, candidate setup and contiguous symbol-chain representation',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_stack_stores_return_words_and_heap_allocation_derived':True,
 'all_actual_af_choices_and_caller_frames_preserved':True,
 'evcon_selected_and_skipped_require_true_recursive_callee_machine_hypotheses':True,
 'application_calls_require_true_evlis_and_apply_machine_hypotheses':True,
 'output_atomic_address_stack_and_capacity_resources_explicit':True,
 'intern_matching_repe_and_first_nul_loop_cpu_world_verified':True,
 'initial_contiguous_symbol_records_and_terminal_zero_verified':True,
 'intern_mismatch_candidate_skip_match_return_and_candidate_setup_verified':True,
 'intern_ordered_first_match_whole_search_and_new_copy_verified':False,
 'primitive_heap_atom_world_laws_discharged':False,'general_mutual_evaluator_machine_refinement_verified':False,
 'general_io_world_trace_conformance_verified':False,'boot_reader_reachability_verified':False,
 'physical_bios_implementation_verified':False,'binary_verified':False,'hardware_correctness_verified':False,
 'local_lean_execution':False,'overall_goal_complete':False}
(root/'evidence/evcon-application-intern-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','module_count','audit_declarations','overall_goal_complete']}))
