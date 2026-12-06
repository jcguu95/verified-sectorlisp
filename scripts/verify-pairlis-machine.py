#!/usr/bin/env python3
"""Bind the finite Pairlis result to audited remote host sources and artifacts."""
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
assert closure['fresh_clean_job_count'] >= 90
assert closure['current_import_closure_verified']
assert closure['historical_receipt_import_closure_verified']
records = {a['source_path']: a for a in map(load, (root/'evidence').glob('machine-rep-closure-*-archive.json'))}
expected = {'PairlisBudget':8, 'PairlisMachine':16, 'PairlisPrelude':8,
            'PairlisFrames':7, 'PairlisFirstCons':4, 'PairlisSecondPrep':7,
            'PairlisSecondCons':2, 'PairlisTail':5, 'PairlisBody':3,
            'PairlisIteration':6, 'PairlisRefinement':4, 'PairlisBytes':3,
            'PairlisRunBytes':3}
proofs = []
for module, count in expected.items():
    path = 'SectorLisp/' + ('' if module == 'PairlisBudget' else 'X86/') + module + '.lean'
    a = records[path]
    assert a['source_sha256'] == sha(root/path)
    assert a['all_imports_fresh_clean'] and a['clean_committed_main_source']
    audits = re.findall(r'^#print axioms ([\w.]+)', (root/path).read_text(), re.M)
    assert len(audits) == count and set(audits) == a['axiom_declarations'].keys()
    assert all(set(v) <= {'propext','Classical.choice','Quot.sound'} for v in a['axiom_declarations'].values())
    proofs.append({k:a[k] for k in ['job_id','repo_head','source_path','source_sha256','artifact_sha256','checkpoint','axiom_declarations']})
assert sum(expected.values()) == 76
report = {
    'scope':'Conditional finite original assembly Pairlis semantics realized by actual fixed-image instructions, with all admitted AF choices and full caller, byte and name frames; whole Eval and concrete I/O remain pending',
    'proof_chain_source_head':subprocess.check_output(['git','rev-parse','HEAD'],cwd=root,text=True).strip(),
    'closure_verification_sha256':sha(closure_path),
    'fresh_clean_job_count':closure['fresh_clean_job_count'],
    'new_pairlis_module_count':len(expected), 'new_pairlis_audit_declarations':sum(expected.values()),
    'proofs':proofs,
    'finite_pairlis_machine_refinement_verified':True,
    'actual_25_times_rounds_plus_2_instruction_budget_verified':True,
    'all_same_budget_actual_af_choice_traces_refined':True,
    'exact_heap_environment_and_pointer_identities_verified':True,
    'actual_stack_and_allocated_heap_byte_footprint_verified':True,
    'complete_symbol_name_and_nul_frame_verified':True,
    'resources_and_environment':[
        'Initial EvalMemoryRep and original finite AssemblyLisp.Pairlis derivation; final semantic frontier below8192 derives the source allocation space budget',
        'Actual input DI/SI/DX encode the parameter, argument and environment pointers; environment pointer bound is explicit',
        'Entry IP344, RuntimeCodeLoaded prefix471, BX2, CS/SS0x7c0, DS from heap representation, DFfalse',
        'Input SP.toNat at least516; input SP.toNat+1 below32768; atomic field bytes belowSP-4',
        'Name table preservation separately requires represented SymbolTableRep and symbolEnd at or belowSP-4',
        'Returns to real continuation404, without RET; preserves original SP, bounded caller words, segments, BX, DF/IF/TF, atomic view, raw BP and BIOS world',
        'Each TEST AF is an independent admitted choice; all observed executions of the derived budget receive the complete semantic and memory post'
    ],
    'evaluator_machine_refinement_verified':False,
    'reader_printer_machine_refinement_verified':False,
    'bios_firmware_implementation_verified':False,
    'binary_verified':False, 'hardware_correctness_verified':False,
    'local_lean_execution':False, 'overall_goal_complete':False
}
(root/'evidence/pairlis-machine-verification.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps({k:report[k] for k in ['fresh_clean_job_count','new_pairlis_module_count','new_pairlis_audit_declarations','finite_pairlis_machine_refinement_verified','evaluator_machine_refinement_verified']}))
