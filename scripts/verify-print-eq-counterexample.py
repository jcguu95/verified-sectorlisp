#!/usr/bin/env python3
"""Bind the initialized-model PRINT discrepancy to remote host kernel evidence."""
import hashlib
import json
import re
import subprocess
from pathlib import Path

root = Path(__file__).resolve().parents[1]
def load(path): return json.loads(path.read_text())
def sha(path): return hashlib.sha256(path.read_bytes()).hexdigest()
closure_path = root/'evidence/machine-rep-closure-verification.json'
closure = load(closure_path)
assert closure['fresh_clean_job_count'] >= 100
assert closure['current_import_closure_verified'] and closure['historical_receipt_import_closure_verified']
records = {a['source_path']:a for a in map(load,(root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected = {'PrintEqFixtureData':4,'PrintEqFixtureDirect':9,
            'EvalPrintEqFixtureData':6,'EvalPrintEqFixtureDirect':7,
            'EvalPrintEqLogicalMismatch':5,'EvalPrintEqLogicalUnique':6,
            'EvalPrintEqCounterexample':2,'PrintEqFixedProfileObstruction':3}
proofs = []
for module,count in expected.items():
    path = 'SectorLisp/X86/'+module+'.lean'
    a = records[path]
    assert a['source_sha256'] == sha(root/path)
    assert a['all_imports_fresh_clean'] and a['clean_committed_main_source']
    names = re.findall(r'^#print axioms ([\w.]+)',(root/path).read_text(),re.M)
    assert len(names) == count and set(names) == a['axiom_declarations'].keys()
    assert all(set(v) <= {'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
    proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
assert sum(expected.values()) == 42
report = {
    'scope':'Closed initialized Apply/Eval-entry counterexamples to retained fixed-profile logical PRINT NIL results, in the explicit identity interrupt-handler architecture model; boot and physical BIOS compatibility are unproved',
    'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
    'closure_verification_sha256':sha(closure_path),
    'fresh_clean_job_count':closure['fresh_clean_job_count'],
    'new_fixture_module_count':8,'new_fixture_audit_declarations':42,'proofs':proofs,
    'initialized_43_actual_apply_trace_verified':True,
    'initialized_112_actual_eval_trace_verified':True,
    'actual_int_iret_and_return_gc_execution_verified':True,
    'exact_result_ax_0e00_non_nil_verified':True,
    'original_16_heap_bytes_preserved_in_eval_fixture_verified':True,
    'fixed_profile_all_logical_apply_and_eval_results_nil_verified':True,
    'no_existential_matching_logical_result_verified':True,
    'initialized_input_universal_refinement_claim_refuted':True,
    'explicit_teletype_request_service_witnesses_verified':True,
    'retained_lisp_print_nil_rule_unchanged':True,
    'model_scope':[
        'Fixed image is loaded in explicitly initialized RAM; two actual INT10 entries vector to 0000:0400 containing IRET',
        'The selected trace uses one allowed false AF choice per undefined TEST/XOR flag and a valid canonical saved FLAGS image',
        'Apply fixture has one allocated argument cell and returns to468 after43 steps; Eval fixture has the ordered proper tree (PRINT (QUOTE EQ)) and returns to80 after112 steps',
        'Both real final AX words are0x0E00; complete Eval restores SP2050/CX32784/DX0 and the original16 heap bytes',
        'E and Q requests with page0/color2 have explicit service annotations at the actual handler snapshots; this is not a proof of physical rendering or arbitrary BIOS execution',
        'Logical uniqueness is established for the concrete distinct builtin-tag profile; the initialized model input is not claimed reachable from boot/reader'
    ],
    'physical_bios_implementation_verified':False,
    'boot_reader_reachability_verified':False,
    'general_io_world_trace_conformance_verified':False,
    'general_evaluator_machine_refinement_verified':False,
    'binary_verified':False,'hardware_correctness_verified':False,
    'local_lean_execution':False,'overall_goal_complete':False
}
(root/'evidence/print-eq-counterexample-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','new_fixture_module_count','new_fixture_audit_declarations','no_existential_matching_logical_result_verified','overall_goal_complete']}))
