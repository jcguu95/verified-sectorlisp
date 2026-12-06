#!/usr/bin/env python3
"""Bind actual GetToken prefixes and serviced PutChar procedure blocks to sealed remote host evidence without local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=304
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected={'X86/GetTokenSites': 3, 'X86/GetTokenStore': 3, 'X86/GetTokenPrefix': 2, 'X86/GetTokenTerminate': 4, 'X86/GetTokenTerminateFrames': 3, 'X86/GetTokenReturn': 1, 'X86/GetTokenSpacePrefix': 3, 'X86/GetTokenNonspaceDispatch': 1, 'X86/GetTokenStoreFrames': 2, 'X86/GetTokenStoreTail': 2, 'X86/GetTokenNonspacePrefix': 1, 'X86/GetTokenKeyboardCall': 1, 'X86/GetTokenKeyboardFrames': 4, 'X86/GetTokenEchoPrelude': 5, 'X86/GetTokenEchoFrames': 4, 'X86/PutCharEntry': 3, 'X86/PutCharBiosCall': 1, 'X86/PutCharBiosFrames': 3, 'X86/PutCharDispatch': 1, 'X86/PutCharReturn': 1, 'X86/PutCharSingle': 1, 'X86/PutCharTokenFrames': 2, 'X86/PutLf': 3, 'X86/TokenByteDecision': 3, 'X86/GetTokenLoopDispatch': 2, 'X86/GetTokenLoopStoreFrames': 3, 'X86/GetTokenLoopSpace': 1, 'X86/GetTokenLoopNonspace': 1, 'X86/PutCharProcedureFrames': 5, 'X86/GetTokenEchoSingle': 1, 'X86/PutCharCrPrefix': 1, 'X86/PutCharCr': 1, 'X86/GetTokenEchoCr': 1, 'X86/GetTokenEchoPost': 2, 'X86/TokenScanSemantics': 3, 'X86/GetTokenLoopPrefix': 1, 'X86/GetTokenKeyboardRepresentation': 3, 'X86/BiosFirmwareWitness': 2, 'X86/GetTokenEchoWitness': 1, 'X86/GetTokenKeyboardEcho': 2, 'X86/TokenDecisionStages': 2, 'X86/GetTokenDecision': 1, 'X86/GetTokenDecisionFrames': 4, 'X86/GetTokenKeyboardDecision': 1, 'X86/GetTokenIteration': 1, 'X86/TokenScanBounds': 3, 'X86/GetTokenLoopResources': 2, 'X86/TokenScanFirmware': 1, 'X86/TokenScanControl': 2, 'X86/GetTokenScanForward': 1, 'X86/GetTokenTerminateSymbols': 2, 'X86/GetTokenEntryPrelude': 2, 'X86/GetTokenEntryResources': 1, 'X86/GetTokenScanFinish': 1, 'X86/TokenScanTailSemantics': 3, 'X86/GetTokenScanProcedure': 1, 'X86/GetTokenProcedure': 1}
proofs=[]
for module,count in expected.items():
 path='SectorLisp/'+module+'.lean';a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert len(names)==count and set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
report={'scope':'Full finite GetToken forward entry-to-caller execution, CR/LF echo, resource invariants and serviced BIOS boundaries',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(expected),'audit_declarations':sum(expected.values()),'proofs':proofs,
 'actual_cpu_prefixes_and_nul_store_return_verified':True,
 'keyboard_and_teletype_require_actual_finite_firmware_and_independent_abi':True,
 'non_cr_putchar_full_procedure_verified':True,
 'cr_to_lf_xor_instruction_verified':True,
 'complete_cr_echo_and_finite_token_loop_verified':True,
 'full_get_token_entry_to_caller_forward_under_explicit_firmware_supply_verified':True,
 'arbitrary_admitted_first_stop_execution_backward_verified':False,
 'get_token_and_get_list_reader_verified':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'primitive_bios_world_conformance_verified':False,
 'boot_reader_printer_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
assert report['module_count']==57 and report['audit_declarations']==116
(root/'evidence/token-bios-blocks-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
