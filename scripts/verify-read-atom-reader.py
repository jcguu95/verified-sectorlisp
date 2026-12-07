#!/usr/bin/env python3
"""Audit pure atomic reader/world/event refinement against sealed remote host evidence; no Lean."""
import hashlib,json,re,subprocess
from pathlib import Path
root=Path(__file__).resolve().parents[1]
def sha(p): return hashlib.sha256(p.read_bytes()).hexdigest()
closure_path=root/'evidence/machine-rep-closure-verification.json'
closure=json.loads(closure_path.read_text())
assert closure['fresh_clean_job_count']>=449
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
sources=['SectorLisp/AssemblyRead.lean', 'SectorLisp/X86/GetTokenEchoRequests.lean', 'SectorLisp/X86/TokenIterationEvents.lean', 'SectorLisp/AssemblyReadWorld.lean', 'SectorLisp/X86/TokenScanEvents.lean', 'SectorLisp/X86/AssemblyReaderRep.lean', 'SectorLisp/X86/GetTokenProcedureEvents.lean', 'SectorLisp/X86/GetObjectScanEvents.lean', 'SectorLisp/X86/GetObjectAtomReaderBackward.lean', 'SectorLisp/X86/BiosExecutionFirstStop.lean', 'SectorLisp/X86/GetObjectAtomReaderForward.lean']
records={a['source_path']:a for a in (json.loads(p.read_text()) for p in (root/'evidence').glob('machine-rep-closure-*-archive.json')) if a['job_id'] not in closure['superseded_historical_archives_preserved']}
proofs=[];audits=0
for path in sources:
 a=records[path]
 assert a['source_sha256']==sha(root/path) and a['all_imports_fresh_clean'] and a['clean_committed_main_source']
 assert a['artifact_sha256']==sha(root/('.lake/build/lib/lean/'+path.removesuffix('.lean')+'.olean'))
 names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
 assert set(names)==a['axiom_declarations'].keys()
 assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
 audits+=len(names)
 proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
assert len(sources)==11 and audits==33
report={'scope':'Atomic READ182 first-caller-return refinement to pure AssemblyReader.Read, complete ReaderRep including BIOS world, and exact key/teletype events; initial finite supply and independent preservation ABI explicit',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'module_count':len(sources),'audit_declarations':audits,'proofs':proofs,
 'pure_mutual_reader_semantics_defined':True,'pure_mutual_reader_world_law_proved':True,
 'actual_scanner_events_include_final_lookahead_and_cr_lf':True,
 'full_atomic_read_constructive_forward_verified':True,
 'arbitrary_admitted_atomic_read_first_caller_return_backward_verified':True,
 'complete_reader_heap_cache_table_pending_and_world_rep_verified':True,
 'same_actual_firmware_and_trace_used_for_event_alignment':True,
 'initial_ram_append_resources_and_finite_firmware_supply_explicit':True,
 'independent_firmware_preservation_abi_explicit':True,
 'general_recursive_list_machine_refinement_verified':False,
 'original_primitive_effects_read_refinement_verified':False,
 'general_mutual_evaluator_machine_refinement_verified':False,
 'physical_bios_hardware_refinement_verified':False,
 'original_lisp_print_nil_rule_changed':False,'local_lean_execution':False}
(root/'evidence/read-atom-reader-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:v for k,v in report.items() if k!='proofs'},indent=2))
