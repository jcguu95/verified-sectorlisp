#!/usr/bin/env python3
"""Bind the scoped runtime foundations report to the full remote host provenance audit."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def load(path): return json.loads(path.read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
closure_path = root / 'evidence/machine-rep-closure-verification.json'
closure = load(closure_path)
assert closure['fresh_clean_job_count'] >= 77
assert closure['current_import_closure_verified']
assert closure['historical_receipt_import_closure_verified']
integration = load(root / 'evidence/runtime-eval-foundation-source-integration.json')
records = {a['source_path']:a for a in map(load,(root/'evidence').glob('machine-rep-closure-*-archive.json'))}
proofs=[]
for original in integration['sources']:
    path=original['source_path']
    a=records[path]
    assert a['source_sha256']==sha(root/path)
    assert a['all_imports_fresh_clean'] and a['clean_committed_main_source']
    names=re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
    assert len(names)==original['requested_audits']
    assert set(names)==a['axiom_declarations'].keys()
    assert all(set(v)<={'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
    proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
assert len(proofs)==18 and sum(len(p['axiom_declarations']) for p in proofs)==120
source=(root/'SectorLisp/AssemblyEval.lean').read_text()
assert 'arguments ≠ .atom 0 →\n        fetch st arguments' in source
report={
 'scope':'verified same-State conservative instruction extensions, explicit interrupt/BIOS service interfaces, assembly semantic profile and actual GC/Cons evaluator-memory bridges; complete evaluator remains pending',
 'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
 'closure_verification_sha256':sha(closure_path),
 'fresh_clean_job_count':closure['fresh_clean_job_count'],
 'new_foundation_module_count':18,'new_foundation_audit_declarations':120,'proofs':proofs,
 'new_foundations_lean_verified':True,
 'same_state_conservative_instruction_extension_verified':True,
 'fixed_232_site_consumed_prefix_and_action_certificates_verified':True,
 'original_core_gc_trace_exactness_in_extended_model_verified':True,
 'actual_interrupt_save_and_iret_frames_verified':True,
 'bios_service_interfaces_with_explicit_abi_conditions_verified':True,
 'assembly_nil_dispatch_guard_verified':True,
 'exact_assembly_heap_atomic_fields_and_encoded_eq_verified':True,
 'actual_gc_cons_to_evaluator_memory_bridge_verified':True,
 'complete_initial_31_symbol_chain_and_name_table_verified':True,
 'environment_contracts':[
   'Core/string/byte instruction actions use the same State; REP is an uninterrupted data action and DF conditions remain explicit',
   'TEST/XOR undefined AF is a separate choice per step; INT defined flag images retain arbitrary reserved-bit choices',
   'BIOS service observations describe processed keys and teletype requests; actual saved return-byte and register/frame obligations are explicit',
   'Full GC and Cons bridges retain existing pointer bounds, capacities, stack floors, exact heap/root identities and full memory frames',
   'Initial names through byte470 use RuntimeCodeLoaded; the initial empty slot471 separately requires CodeLoaded',
   'READ/PRINT primitive effects are pending interfaces, with raw BP/world and undefined PRINT return represented explicitly'
 ],
 'dynamic_reachable_control_flow_complete':False,
 'bios_firmware_implementation_verified':False,
 'reader_printer_machine_refinement_verified':False,
 'evaluator_machine_refinement_verified':False,'binary_verified':False,
 'hardware_correctness_verified':False,'local_lean_execution':False,'overall_goal_complete':False
}
(root/'evidence/runtime-eval-foundation-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','new_foundation_module_count','new_foundation_audit_declarations','new_foundations_lean_verified','evaluator_machine_refinement_verified','binary_verified']}))
