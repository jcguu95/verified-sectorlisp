#!/usr/bin/env python3
"""Bind actual GetToken prefixes and serviced PutChar procedure blocks to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=270
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/GetTokenSites': 3, 'X86/GetTokenStore': 3, 'X86/GetTokenPrefix': 2, 'X86/GetTokenTerminate': 4, 'X86/GetTokenTerminateFrames': 3, 'X86/GetTokenReturn': 1, 'X86/GetTokenSpacePrefix': 3, 'X86/GetTokenNonspaceDispatch': 1, 'X86/GetTokenStoreFrames': 2, 'X86/GetTokenStoreTail': 2, 'X86/GetTokenNonspacePrefix': 1, 'X86/GetTokenKeyboardCall': 1, 'X86/GetTokenKeyboardFrames': 4, 'X86/GetTokenEchoPrelude': 5, 'X86/GetTokenEchoFrames': 4, 'X86/PutCharEntry': 3, 'X86/PutCharBiosCall': 1, 'X86/PutCharBiosFrames': 3, 'X86/PutCharDispatch': 1, 'X86/PutCharReturn': 1, 'X86/PutCharSingle': 1, 'X86/PutCharTokenFrames': 2, 'X86/PutLf': 3}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Actual GetToken CPU prefixes, NUL return, keyboard and teletype firmware boundaries, and non-CR PutChar procedure',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_cpu_prefixes_and_nul_store_return_verified':True,
 'keyboard_and_teletype_require_actual_finite_firmware_and_independent_abi':True,
 'non_cr_putchar_full_procedure_verified':True,
 'cr_to_lf_xor_instruction_verified':True,
 'complete_cr_echo_and_finite_token_loop_verified':False,
 'get_token_and_get_list_reader_verified':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'primitive_bios_world_conformance_verified':False,
 'boot_reader_printer_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
assert report['module_count']==23 and report['audit_declarations']==54
(root/'evidence/token-bios-blocks-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
