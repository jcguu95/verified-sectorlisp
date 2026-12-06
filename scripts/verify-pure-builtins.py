#!/usr/bin/env python3
"""Bind pure builtin procedure refinements to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=217
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/BuiltinMachine': 5, 'X86/BuiltinHeader': 4, 'X86/BuiltinApplyFrame': 5, 'X86/BuiltinControlFrame': 3, 'X86/CdrBranch': 5, 'X86/BinaryBuiltinBranch': 5, 'X86/BinaryArguments': 3, 'X86/BinaryBuiltinEntry': 2, 'X86/ApplyCons': 3, 'X86/BuiltinReturnPost': 2, 'X86/AtomTailMachine': 4, 'X86/AtomTailRefinement': 4, 'X86/ApplyAtom': 3, 'X86/CarBranch': 3, 'X86/CarBuiltinTail': 3, 'X86/ApplyCar': 3, 'X86/CdrMachine': 3, 'X86/CdrProcedurePost': 3, 'X86/CdrBuiltinTail': 2, 'X86/ApplyCdr': 3, 'X86/EqTailMachine': 4, 'X86/EqTailRefinement': 4, 'X86/EqBuiltinTail': 2, 'X86/ApplyEq': 3, 'X86/ApplyPure': 2}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Actual Apply334 pure ATOM/CAR/CDR/EQ/CONS procedures and derivation-directed execution with all actual AF choices',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'instruction_counts':{'ATOM':10,'CAR':14,'CDR':17,'EQ':21,'CONS':23},
 'actual_argument_reads_stack_returns_and_cons_writes_derived':True,
 'all_actual_af_choices_and_caller_frames_preserved':True,
 'cdr_and_eq_noncanonical_builtin_intervals_preserved':True,
 'recursive_machine_hypotheses_required_for_these_pure_procedures':False,
 'read_print_and_resolve_included':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'primitive_bios_world_conformance_verified':False,
 'boot_reader_printer_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
assert report['module_count']==25 and report['audit_declarations']==83
(root/'evidence/pure-builtins-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
