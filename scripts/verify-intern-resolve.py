#!/usr/bin/env python3
"""Bind named resolve and complete Intern procedure refinements to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=244
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/InternCopyBytes': 5, 'X86/InternCopyTable': 3, 'X86/InternSemantics': 4, 'X86/InternSave': 6, 'X86/InternSaveFrames': 4, 'X86/InternPreparation': 4, 'X86/InternPreparationRep': 4, 'X86/InternCandidate': 1, 'X86/InternCandidateSkipBudget': 1, 'X86/InternCandidateRejectFixed': 1, 'X86/InternSearchFrames': 6, 'X86/InternSearchRepresentation': 4, 'X86/InternOrderedSearch': 2, 'X86/InternFoundProcedure': 1, 'X86/InternMissingSearch': 2, 'X86/InternCopyFrames': 5, 'X86/InternCopyReturn': 1, 'X86/InternCopyRepresentation': 3, 'X86/InternMissingReturn': 1, 'X86/InternNewNameLoop': 1, 'X86/InternNewNameProcedure': 1, 'X86/InternProcedure': 1, 'X86/ResolveDispatch': 4, 'X86/ResolvePrelude': 6, 'X86/ResolveFrames': 3, 'X86/ResolveAssociation': 1, 'X86/ApplyNamedProcedure': 2}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Named resolver and complete Intern189 existing-name and new-name procedures with all actual AF choices',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_stack_stores_byte_copy_and_return_words_derived':True,
 'ordered_first_match_and_missing_search_derived':True,
 'intern_existing_and_new_name_full_procedures_verified':True,
 'full_heap_atomic_cache_token_table_and_caller_frames_preserved':True,
 'append_resources_required_only_for_missing_names':True,
 'next_empty_byte_requires_original_zero_and_stack_separation':True,
 'all_actual_af_choices_and_caller_frames_preserved':True,
 'named_apply_requires_true_recursive_apply_machine_hypothesis':True,
 'get_token_and_get_list_reader_verified':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'primitive_bios_world_conformance_verified':False,
 'boot_reader_printer_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
assert report['module_count']==27 and report['audit_declarations']==77
(root/'evidence/intern-resolve-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
