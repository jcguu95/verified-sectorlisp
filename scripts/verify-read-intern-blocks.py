#!/usr/bin/env python3
"""Verify whole atomic READ and Intern blocks against sealed remote host evidence; no local Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=438
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
sources=['SectorLisp/X86/GetObjectTokenCallSite.lean', 'SectorLisp/X86/GetObjectTokenPrelude.lean', 'SectorLisp/X86/GetObjectTokenUntilCall.lean', 'SectorLisp/X86/GetObjectTokenEntryResources.lean', 'SectorLisp/X86/TokenScanLexeme.lean', 'SectorLisp/X86/TokenScanSavedCharacter.lean', 'SectorLisp/X86/GetTokenProcedureCharacter.lean', 'SectorLisp/X86/GetObjectTokenBackward.lean', 'SectorLisp/X86/GetObjectTokenDispatchBridge.lean', 'SectorLisp/X86/GetObjectTokenBranchBackward.lean', 'SectorLisp/X86/GetObjectTokenAtomBridge.lean', 'SectorLisp/X86/InternSites.lean', 'SectorLisp/X86/InternUntilHeads.lean', 'SectorLisp/X86/InternCallerGuards.lean', 'SectorLisp/X86/InternPreparationCallerPrefix.lean', 'SectorLisp/X86/InternEntryCallerPrefix.lean', 'SectorLisp/X86/InternCandidateCompareResources.lean', 'SectorLisp/X86/InternCandidateReloadCallerPrefix.lean', 'SectorLisp/X86/InternCandidatePreludeCallerPrefix.lean', 'SectorLisp/X86/InternCompareCallerHead.lean', 'SectorLisp/X86/InternMatchCallerReturn.lean', 'SectorLisp/X86/InternMismatchCallerPrefix.lean', 'SectorLisp/X86/InternScanCallerPrefix.lean', 'SectorLisp/X86/InternScanNextCallerPrefix.lean', 'SectorLisp/X86/InternCandidateSkipCallerPrefix.lean', 'SectorLisp/X86/InternCandidateCallerCases.lean', 'SectorLisp/X86/InternOrderedSearchCallerReturn.lean', 'SectorLisp/X86/InternFoundCallerReturn.lean', 'SectorLisp/X86/InternMissingCopyCallerPrefix.lean', 'SectorLisp/X86/InternCopyCallerReturn.lean', 'SectorLisp/X86/InternNewNameCallerReturn.lean', 'SectorLisp/X86/InternProcedureCallerReturn.lean', 'SectorLisp/X86/GetObjectTokenAtomCallerReturn.lean', 'SectorLisp/X86/GetObjectTokenFirstStop.lean', 'SectorLisp/X86/GetTokenEchoLowerFrame.lean', 'SectorLisp/X86/GetTokenLoopLowerFrame.lean', 'SectorLisp/X86/GetTokenIterationLowerFrame.lean', 'SectorLisp/X86/GetTokenScanLowerFrame.lean', 'SectorLisp/X86/GetTokenProcedureLowerFrame.lean', 'SectorLisp/X86/GetTokenProcedureReturnLowerFrame.lean', 'SectorLisp/X86/GetTokenAppendResources.lean', 'SectorLisp/X86/GetObjectTokenAppendEntry.lean', 'SectorLisp/X86/GetObjectTokenCallerFrames.lean', 'SectorLisp/X86/GetObjectAtomState.lean', 'SectorLisp/X86/GetObjectAtomForward.lean', 'SectorLisp/X86/GetObjectAtomSegmentedBackward.lean', 'SectorLisp/X86/BiosExecutionUntilCut.lean', 'SectorLisp/X86/GetObjectCallerCut.lean', 'SectorLisp/X86/GetObjectCallerPrelude.lean', 'SectorLisp/X86/GetTokenCallerDispatch.lean', 'SectorLisp/X86/GetTokenCallerPrefix.lean', 'SectorLisp/X86/GetTokenCallerKeyboard.lean', 'SectorLisp/X86/GetObjectCallerDepth.lean', 'SectorLisp/X86/GetTokenCallerEchoPrelude.lean', 'SectorLisp/X86/PutCharCallerEntry.lean', 'SectorLisp/X86/PutCharCallerTail.lean', 'SectorLisp/X86/GetTokenCallerEchoSingle.lean', 'SectorLisp/X86/PutCharCallerCrPrefix.lean', 'SectorLisp/X86/PutCharCallerCr.lean', 'SectorLisp/X86/GetTokenCallerEchoCr.lean', 'SectorLisp/X86/GetTokenCallerEcho.lean', 'SectorLisp/X86/GetTokenCallerKeyboardEcho.lean', 'SectorLisp/X86/TokenDecisionCallerStage.lean', 'SectorLisp/X86/GetTokenCallerDecision.lean', 'SectorLisp/X86/GetTokenCallerKeyboardDecision.lean', 'SectorLisp/X86/GetTokenCallerIteration.lean', 'SectorLisp/X86/GetTokenCallerScan.lean', 'SectorLisp/X86/GetObjectCallerScan.lean', 'SectorLisp/X86/GetTokenCallerReturn.lean', 'SectorLisp/X86/GetObjectCallerTokenReturn.lean', 'SectorLisp/X86/GetObjectCallerDispatch.lean', 'SectorLisp/X86/GetObjectCallerTokenBranch.lean', 'SectorLisp/X86/GetObjectCallerReadCases.lean', 'SectorLisp/X86/GetObjectAtomProcedureCorrespondence.lean']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json')) if a['job_id'] not in closure['superseded_historical_archives_preserved']}
proofs=[];audits=0
for path in sources:
 a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 audits+=len(names)
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
assert len(sources)==74 and audits==125
report={'scope':'Full atomic READ182 and Intern189 actual execution correspondence with complete caller/heap/token/ordered-table frames; initial finite BIOS supply and independent ABI remain explicit',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(sources),'audit_declarations':audits,'proofs':proofs,
 'full_intern_forward_and_arbitrary_first_caller_return_backward_verified':True,
 'whole_read_trace_scanner_return_dispatch_intern_segments_derived':True,
 'full_atomic_read_forward_and_arbitrary_first_caller_return_backward_verified':True,
 'computed_nonopening_token_is_semantic_branch_input':True,
 'new_name_zero_and_save_separation_are_initial_ram_resources':True,
 'keyboard_teletype_require_finite_firmware_supply_and_independent_abi':True,
 'opening_list_branch_retains_actual_entry_and_same_caller_tail':True,
 'general_recursive_list_read_verified':False,
 'pure_mutual_reader_semantic_event_world_refinement_verified':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'arbitrary_unannotated_architecture_execution_correctness_verified':False,
 'physical_bios_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
(root/'evidence/read-intern-blocks-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
